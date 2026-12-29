-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Core Definitions for Hadwiger Illumination of Three- and Four-Level Polytopes

All definitions referenced in the top-level theorem statements of
*Four-Level Polytopes Without Triangular Two-Faces and All Three-Level 3D Polytopes
Satisfy Hadwiger's (1957) Illumination Conjecture* live in this single file:
- Relative-hull geometry and illumination (`affineDim`, `IlluminatesBy`, `IlluminatesSet`,
  `Illuminates`, `minLights`, `illuminationNumber`, `simIlluminationNumber`),
- Convex bodies, polytopes, vertices, exposed faces, edges, facets, two-faces, triangles,
  `k`-level polytopes (`IsKLevel`, `IsThreeLevel`, `IsFourLevel`), parallelotopes,
  and affine equivalence (`IsAffineEquivSet`, `IsAffineProductOf`),
- Extreme faces of affine heights (`minFace`, `maxFace`) and quotient projection cones,
- Vertex generation (`IsVertexGenerated`), the pentagon `pentagonH`, diagonal cube quotients
  `diagCubeQuotient`, and their products (`vgProduct`),
- Antipodality (`AreAntipodal`, `maxAntipodalCard`), compatibility (`AreCompatible`),
  independence (`IsIndependentCompat`), transitive orientations (`HasTransitiveOrientationCompat`),
  translate unions (`translateUnion`), volume ratios (`volumeRatio`), and measure domination
  (`measureUnionMass`),
- Open orthants (`openOrthant`, `openOrthantSub`, `negSign`), universal orthant illumination
  (`UniversalOrthantIllumIn`, `HasUniversalOrthantIllum`), and the published external input
  `TenPointIllumination3D` ([6, Corollary 1.4]).
-/

@[expose] public section

namespace FewLevelIllumination

open scoped ENNReal

section General

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Affine dimension of a set `K ⊆ E`: the `ℝ`-dimension of its direction space `vectorSpan ℝ K`
(returns `0` if `vectorSpan ℝ K` is infinite-dimensional). -/
noncomputable def affineDim (K : Set E) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ K)

/-- A direction `v` illuminates a point `x` of `K` (working in the affine hull of `K`)
if `x + s • v` lies in the relative interior `intrinsicInterior ℝ K` for some `s > 0`.
For `x ∈ intrinsicFrontier ℝ K` with `K` closed, this automatically forces `v ≠ 0`. -/
def IlluminatesBy (K : Set E) (v x : E) : Prop :=
  ∃ s : ℝ, 0 < s ∧ x + s • v ∈ intrinsicInterior ℝ K

/-- A set of directions `V` illuminates every point of a subset `S`. -/
def IlluminatesSet (K : Set E) (V S : Set E) : Prop :=
  ∀ x ∈ S, ∃ v ∈ V, IlluminatesBy K v x

/-- A set of directions `V` illuminates `K` if every point of the relative boundary
`intrinsicFrontier ℝ K` is illuminated by some `v ∈ V`. -/
def Illuminates (K : Set E) (V : Set E) : Prop :=
  IlluminatesSet K V (intrinsicFrontier ℝ K)

open scoped Classical in
/-- Minimum number `m(Y)` of directions illuminating a finitely illuminable subset `Y ⊆ ∂K`
(`0` if `Y` is empty, or by Lean's totalized `ℕ`-infimum `sInf ∅ = 0` when no finite
illuminating set exists; finite illuminability is proved separately for finite-dimensional
convex bodies in `Basic.lean`). -/
noncomputable def minLights (K : Set E) (Y : Set E) : ℕ :=
  if Y.Nonempty then
    sInf {n : ℕ | ∃ V : Finset E, V.card ≤ n ∧ IlluminatesSet K (V : Set E) Y}
  else 0

open scoped Classical in
/-- The illumination number `I(K)` of `K`, working in its affine hull.
A 0-dimensional point has empty relative frontier and illumination number `1`. -/
noncomputable def illuminationNumber (K : Set E) : ℕ :=
  if (intrinsicFrontier ℝ K).Nonempty then
    sInf {n : ℕ | ∃ V : Finset E, V.card ≤ n ∧ Illuminates K (V : Set E)}
  else 1

/-- The standard unit cube `[0, 1]^d` in `Fin d → ℝ`. -/
def unitCube (d : ℕ) : Set (Fin d → ℝ) :=
  {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}

/-- The `{0, 1}^d` corner vector associated to a Boolean word `v : Fin d → Bool`. -/
def cornerVec {d : ℕ} (v : Fin d → Bool) : Fin d → ℝ :=
  fun i => if v i then 1 else 0

/-- A convex body (in its affine hull): convex, compact, and nonempty. -/
def IsConvexBody (K : Set E) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ K.Nonempty

/-- A parallelotope (or box) is an invertible affine image of `[0, 1]^d` in `E`,
where `d = affineDim K` (a point is a 0-dimensional parallelotope). -/
def IsParallelotope (K : Set E) : Prop :=
  ∃ e : (Fin (affineDim K) → ℝ) →ᵃ[ℝ] E,
    Function.Injective e ∧ e '' unitCube (affineDim K) = K

/-- A real polytope is the convex hull of a finite set of points. -/
def IsPolytope (K : Set E) : Prop :=
  ∃ S : Finset E, K = convexHull ℝ (S : Set E)

/-- A vertex of `K` is an extreme point of `K`. -/
def IsVertex (K : Set E) (v : E) : Prop :=
  v ∈ Set.extremePoints ℝ K

/-- A nonempty exposed face of `K` (including `K` itself via `φ = 0`). -/
def IsExposedFace (K F : Set E) : Prop :=
  F ⊆ K ∧ F.Nonempty ∧
    ∃ φ : E →ᵃ[ℝ] ℝ, (∀ x ∈ K, 0 ≤ φ x) ∧ F = {x ∈ K | φ x = 0}

/-- A facet of `K` is a proper nonempty exposed face of codimension `1` in `affineSpan ℝ K`. -/
def IsFacet (K F : Set E) : Prop :=
  F ⊆ K ∧ F.Nonempty ∧ F ≠ K ∧
    (∃ φ : E →ᵃ[ℝ] ℝ, (∀ x ∈ K, 0 ≤ φ x) ∧ F = {x ∈ K | φ x = 0}) ∧
    affineDim F + 1 = affineDim K

/-- The set of facet directions of `K`: one direction subspace per parallel family of facets. -/
def facetDirections (K : Set E) : Set (Submodule ℝ E) :=
  {W | ∃ F, IsFacet K F ∧ vectorSpan ℝ F = W}

/-- Normalized affine height on `K` with range `[0, 1]` that is constant on every facet of `K`
whose direction subspace equals `W`. This predicate does not itself assert `W ∈ facetDirections K`
(otherwise the constancy condition is vacuous); facet-direction membership is supplied as a
separate hypothesis where needed. -/
def IsDirectionHeight (K : Set E) (W : Submodule ℝ E) (h : E →ᵃ[ℝ] ℝ) : Prop :=
  h '' K = Set.Icc (0 : ℝ) 1 ∧
    ∀ F, IsFacet K F → vectorSpan ℝ F = W → ∃ c : ℝ, ∀ x ∈ F, h x = c

/-- An edge of `K` is a 1-dimensional exposed face of `K`. -/
def IsEdge (K e : Set E) : Prop :=
  e ⊆ K ∧ e.Nonempty ∧
    (∃ φ : E →ᵃ[ℝ] ℝ, (∀ x ∈ K, 0 ≤ φ x) ∧ e = {x ∈ K | φ x = 0}) ∧
    affineDim e = 1

/-- Two distinct vertices of `K` are edge neighbors if they lie on a common edge of `K`. -/
def IsEdgeNeighbor (K : Set E) (v u : E) : Prop :=
  IsVertex K v ∧ IsVertex K u ∧ v ≠ u ∧ ∃ e, IsEdge K e ∧ v ∈ e ∧ u ∈ e

/-- A two-dimensional face of `K` (a 2-polytope counts as its own two-face via `φ = 0`). -/
def IsTwoFace (K F : Set E) : Prop :=
  IsExposedFace K F ∧ affineDim F = 2

/-- A triangle is a 2-dimensional polytope with exactly 3 vertices. -/
def IsTriangle (F : Set E) : Prop :=
  IsPolytope F ∧ affineDim F = 2 ∧ {v | IsVertex F v}.ncard = 3

/-- `K` has no triangular two-face. -/
def HasNoTriangularTwoFace (K : Set E) : Prop :=
  ∀ F, IsTwoFace K F → ¬ IsTriangle F

/-- The number `T_K` of triangular two-faces of `K`. -/
noncomputable def triangularTwoFaceCount (K : Set E) : ℕ :=
  {F : Set E | IsTwoFace K F ∧ IsTriangle F}.ncard

/-- The `k`-level condition on facet slacks: every facet slack takes at most `k` distinct values
on `V(K)` (does not itself assert `IsPolytope K`, which is supplied separately). -/
def IsKLevel (k : ℕ) (K : Set E) : Prop :=
  ∀ F, IsFacet K F → ∀ φ : E →ᵃ[ℝ] ℝ,
    (∀ x ∈ K, 0 ≤ φ x) → F = {x ∈ K | φ x = 0} →
    (φ '' {v | IsVertex K v}).ncard ≤ k

/-- Three-level condition (`IsKLevel 3`): every facet slack takes at most `3` distinct values on
`V(K)`. Does not itself assert `IsPolytope K`; polytopality is supplied separately in the
theorem hypotheses. -/
def IsThreeLevel (K : Set E) : Prop :=
  IsKLevel 3 K

/-- Four-level condition (`IsKLevel 4`): every facet slack takes at most `4` distinct values on
`V(K)`. Does not itself assert `IsPolytope K` or existence of facets; polytopality is supplied
separately in the theorem hypotheses. -/
def IsFourLevel (K : Set E) : Prop :=
  IsKLevel 4 K

/-- Two points of `K` are antipodal if they lie on distinct parallel supporting hyperplanes
on opposite sides of `K`. -/
def AreAntipodal (K : Set E) (x y : E) : Prop :=
  x ∈ K ∧ y ∈ K ∧
    ∃ ℓ : E →ₗ[ℝ] ℝ, (∀ z ∈ K, ℓ x ≤ ℓ z ∧ ℓ z ≤ ℓ y) ∧ ℓ x < ℓ y

/-- Supremum in `ℕ` of cardinalities of finite pairwise antipodal subsets of `K`. When the set
of attainable cardinalities is bounded and nonempty (as proved separately on finite-dimensional
convex bodies and the compared product family in `VertexGenerated.lean`), this is the maximum
cardinality of a pairwise antipodal finite subset of `K`; without boundedness, `sSup` on `ℕ`
defaults to `0`. -/
noncomputable def maxAntipodalCard (K : Set E) : ℕ :=
  sSup {n : ℕ | ∃ A : Finset E, A.card = n ∧ (A : Set E) ⊆ K ∧
    ∀ x ∈ A, ∀ y ∈ A, x ≠ y → AreAntipodal K x y}

/-- Two distinct points `x, y` are compatible in `K` if one direction illuminates both. -/
def AreCompatible (K : Set E) (x y : E) : Prop :=
  x ≠ y ∧ ∃ v : E, IlluminatesBy K v x ∧ IlluminatesBy K v y

/-- Affine equivalence of sets `K₁ ⊆ E` and `K₂ ⊆ F` in their affine hulls. -/
def IsAffineEquivSet (K₁ : Set E) (K₂ : Set F) : Prop :=
  ∃ e : E →ᵃ[ℝ] F, Set.InjOn e (affineSpan ℝ K₁) ∧ e '' K₁ = K₂

/-- A family of `r` factors `F j ⊆ (Fin (m j) → ℝ)` each satisfying `P`, affinely equivalent
to `K` in their affine hulls. -/
def IsAffineProductOf (P : ∀ {m : ℕ}, Set (Fin m → ℝ) → Prop) (K : Set E) : Prop :=
  ∃ (r : ℕ) (m : Fin r → ℕ) (F : ∀ j : Fin r, Set (Fin (m j) → ℝ)),
    (∀ j, P (F j)) ∧
    ∃ e : ((j : Fin r) → Fin (m j) → ℝ) →ᵃ[ℝ] E,
      Set.InjOn e (affineSpan ℝ (Set.pi Set.univ F)) ∧
      e '' Set.pi Set.univ F = K

/-- Minimizing face of an affine function `f` on `K`. -/
def minFace (K : Set E) (f : E →ᵃ[ℝ] ℝ) : Set E :=
  {x ∈ K | ∀ y ∈ K, f x ≤ f y}

/-- Maximizing face of an affine function `f` on `K`. -/
def maxFace (K : Set E) (f : E →ᵃ[ℝ] ℝ) : Set E :=
  {x ∈ K | ∀ y ∈ K, f y ≤ f x}

/-- A 2-dimensional parallelogram: 2-dimensional parallelotope. -/
def IsParallelogram (F : Set E) : Prop :=
  affineDim F = 2 ∧ IsParallelotope F

/-- A set `F` is centrally symmetric if it has a center of symmetry `c`. -/
def IsCentrallySymmetric (F : Set E) : Prop :=
  ∃ c : E, ∀ x : E, x ∈ F ↔ (2 : ℝ) • c - x ∈ F

/-- Bare two-level vertex condition: some affine function takes exactly two distinct values on
the vertices of `F` (so `V(F)` lies on two parallel hyperplanes in general, without imposing
a dimension bound on `F`). When combined with a separate two-face hypothesis (`affineDim F = 2`,
as in `theorem_1_8`), those two fibers are two parallel lines in `affineSpan ℝ F`. -/
def VerticesOnTwoParallelLines (F : Set E) : Prop :=
  ∃ φ : E →ᵃ[ℝ] ℝ, (φ '' {v | IsVertex F v}).ncard = 2

/-- The coordinate-sum affine function `x ↦ ∑_{i < r} x_i` on `ℝ^d` witnessing sharpness in Theorem 1.2. -/
def coordSum (d r : ℕ) : (Fin d → ℝ) →ᵃ[ℝ] ℝ :=
  LinearMap.toAffineMap
    { toFun := fun x => ∑ i : Fin d, if i.val < r then x i else 0
      map_add' := fun x y => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp
      map_smul' := fun c x => by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> ring }

end General

section VertexGeneratedAndFactors

/-- A polytope `K` is vertex generated if `K + V(K) = 2K`. -/
def IsVertexGenerated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Set E) : Prop :=
  (⋃ v ∈ {v : E | IsVertex K v}, (fun x => x + v) '' K) = (fun x => (2 : ℝ) • x) '' K

/-- The pentagon `H = conv([0, 1]^2 ∪ {(-1/2, 1/2)})` in `ℝ^2`. -/
noncomputable def pentagonH : Set (Fin 2 → ℝ) :=
  convexHull ℝ (unitCube 2 ∪ {![(-1 / 2 : ℝ), (1 / 2 : ℝ)]})

/-- The diagonal line `ℝ(1, ..., 1)` in `ℝ^k`. -/
def diagLine (k : ℕ) : Submodule ℝ (Fin k → ℝ) :=
  Submodule.span ℝ {fun _ : Fin k => (1 : ℝ)}

/-- The quotient space `ℝ^k / ℝ(1, ..., 1)`. -/
abbrev diagCubeQuotientSpace (k : ℕ) :=
  (Fin k → ℝ) ⧸ diagLine k

instance instIsClosedDiagLine (k : ℕ) : IsClosed (diagLine k : Set (Fin k → ℝ)) :=
  Submodule.closed_of_finiteDimensional (diagLine k)

/-- The diagonal cube quotient `Z_k`, image of `[0, 1]^k` in `ℝ^k / ℝ(1, ..., 1)`. -/
def diagCubeQuotient (k : ℕ) : Set (diagCubeQuotientSpace k) :=
  (diagLine k).mkQ '' unitCube k

/-- Ambient product space for `[0, 1]^a × H^b × ∏_ℓ Z_{k_ℓ}`. -/
abbrev VGProductSpace (a b : ℕ) (ks : List ℕ) :=
  (Fin a → ℝ) × (Fin b → Fin 2 → ℝ) × ((i : Fin ks.length) → diagCubeQuotientSpace (ks.get i))

/-- The explicit vertex-generated three-level product `[0, 1]^a × H^b × ∏_ℓ Z_{k_ℓ}`. -/
noncomputable def vgProduct (a b : ℕ) (ks : List ℕ) : Set (VGProductSpace a b ks) :=
  unitCube a ×ˢ (Set.pi Set.univ (fun _ : Fin b => pentagonH) ×ˢ
    Set.pi Set.univ (fun i : Fin ks.length => diagCubeQuotient (ks.get i)))

/-- A factor allowed in Theorem 1.8: a unit segment `[0, 1]`, a three-level polygon,
or a diagonal cube quotient `Z_k` with `k ≥ 3`. -/
def IsThreeLevelFactor {m : ℕ} (G : Set (Fin m → ℝ)) : Prop :=
  (m = 1 ∧ G = unitCube m) ∨
  (IsPolytope G ∧ affineDim G = 2 ∧ IsThreeLevel G) ∨
  (∃ k : ℕ, 3 ≤ k ∧ IsAffineEquivSet G (diagCubeQuotient k))

end VertexGeneratedAndFactors

section CompatibilityAndMeasures

variable {d : ℕ}

/-- `Q` is an independent set in the compatibility graph of `K`. -/
def IsIndependentCompat (K : Set (Fin d → ℝ)) (Q : Finset (Fin d → ℝ)) : Prop :=
  ∀ x ∈ Q, ∀ y ∈ Q, ¬ AreCompatible K x y

/-- The compatibility graph on `P` admits a transitive orientation. -/
def HasTransitiveOrientationCompat (K : Set (Fin d → ℝ)) (P : Finset (Fin d → ℝ)) : Prop :=
  ∃ dir : (Fin d → ℝ) → (Fin d → ℝ) → Prop,
    (∀ x ∈ P, ∀ y ∈ P, AreCompatible K x y ↔ (dir x y ∨ dir y x)) ∧
    (∀ x ∈ P, ∀ y ∈ P, dir x y → ¬ dir y x) ∧
    (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, dir x y → dir y z → dir x z)

/-- The translate union `K + Y = ⋃_{y ∈ Y} (K + y)`. -/
def translateUnion (K : Set (Fin d → ℝ)) (Y : Finset (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  ⋃ y ∈ Y, (fun p => p + y) '' K

/-- The normalized volume ratio `|K + Y| / |K|` using product Lebesgue measure on `ℝ^d`. -/
noncomputable def volumeRatio (K : Set (Fin d → ℝ)) (Y : Finset (Fin d → ℝ)) : ℝ :=
  (MeasureTheory.volume (translateUnion K Y)).toReal / (MeasureTheory.volume K).toReal

/-- Translate `μ_y` of a Borel measure `μ` by `y`: pushforward under `t ↦ t + y`. -/
noncomputable def translateMeasure (μ : MeasureTheory.Measure (Fin d → ℝ)) (y : Fin d → ℝ) :
    MeasureTheory.Measure (Fin d → ℝ) :=
  μ.map (fun t => t + y)

/-- Real-valued Radon–Nikodym integral `V_μ(Y)` computed against `ν = ∑_{y ∈ Y} μ_y` via
`ENNReal.toReal` (`0` if `Y = ∅`, or if the extended integral is infinite). When `μ` is a
Borel probability measure (as assumed in `theorem_1_9`, and justified in `TransitiveOrder.lean`),
the integral is finite and equals the least total mass of a Borel measure dominating every
translate `μ_y` for `y ∈ Y`. -/
noncomputable def measureUnionMass (μ : MeasureTheory.Measure (Fin d → ℝ))
    (Y : Finset (Fin d → ℝ)) : ℝ :=
  let ν : MeasureTheory.Measure (Fin d → ℝ) := ∑ y ∈ Y, translateMeasure μ y
  (∫⁻ z, (Y.sup fun y => (translateMeasure μ y).rnDeriv ν z) ∂ν).toReal

end CompatibilityAndMeasures

section OrthantsAndSimultaneous

/-- Opposite sign pattern `-s` for `s : Fin d → Bool`. -/
def negSign {d : ℕ} (s : Fin d → Bool) : Fin d → Bool :=
  fun i => !(s i)

/-- Open orthant in `ℝ^d` determined by a dual basis `A` and sign pattern `s : Fin d → Bool`
(`true` = positive, `false` = negative). -/
def openOrthant {d : ℕ}
    (A : Module.Basis (Fin d) ℝ (Module.Dual ℝ (Fin d → ℝ)))
    (s : Fin d → Bool) : Set (Fin d → ℝ) :=
  {v : Fin d → ℝ | ∀ i : Fin d, if s i then 0 < A i v else A i v < 0}

/-- Open orthant inside a subspace `W ≤ E` determined by a dual basis `A` of `W`. -/
def openOrthantSub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Submodule ℝ E} {p : ℕ}
    (A : Module.Basis (Fin p) ℝ (Module.Dual ℝ W))
    (s : Fin p → Bool) : Set E :=
  {v : E | ∃ hv : v ∈ W, ∀ i : Fin p, if s i then 0 < A i ⟨v, hv⟩ else A i ⟨v, hv⟩ < 0}

/-- A set `K` is illuminated by every selection of one direction per open orthant of a dual
basis `A` of `vectorSpan ℝ K`. -/
def UniversalOrthantIllumIn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E)
    (A : Module.Basis (Fin (affineDim K)) ℝ (Module.Dual ℝ (vectorSpan ℝ K))) : Prop :=
  ∀ f : (Fin (affineDim K) → Bool) → E,
    (∀ s, f s ∈ openOrthantSub A s) →
    Illuminates K (Set.range f)

/-- There exist linear coordinates on `vectorSpan ℝ K` with universal orthant illumination. -/
def HasUniversalOrthantIllum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) : Prop :=
  ∃ A : Module.Basis (Fin (affineDim K)) ℝ (Module.Dual ℝ (vectorSpan ℝ K)),
    UniversalOrthantIllumIn K A

/-- Simultaneous illumination of a family of `m` bodies `Ks` in `ℝ^d`. -/
def IlluminatesSimultaneously {d m : ℕ} (Ks : Fin m → Set (Fin d → ℝ))
    (V : Set (Fin d → ℝ)) : Prop :=
  ∀ i : Fin m, Illuminates (Ks i) V

open scoped Classical in
/-- Simultaneous illumination number `I(K_1, ..., K_m)` of a family of `m` bodies in `ℝ^d`. -/
noncomputable def simIlluminationNumber {d m : ℕ} (Ks : Fin m → Set (Fin d → ℝ)) : ℕ :=
  sInf {n : ℕ | ∃ V : Finset (Fin d → ℝ), V.card ≤ n ∧ IlluminatesSimultaneously Ks (V : Set _)}

end OrthantsAndSimultaneous

section ExternalInputs

/-- Published external input [6, Corollary 1.4] (D. Goel,
*Hadwiger's (1957) Illumination Conjecture Holds for Polytopes Where No Direction Illuminates
Three Vertices*, Zenodo, doi:10.5281/zenodo.25705722, December 28, 2026):
every set of at most `10` boundary points of a `3`-dimensional non-parallelotope convex body
can be illuminated by at most `7` directions. -/
def TenPointIllumination3D : Prop :=
  ∀ (K : Set (Fin 3 → ℝ)), IsConvexBody K → affineDim K = 3 → ¬ IsParallelotope K →
    ∀ (X : Finset (Fin 3 → ℝ)), (X : Set (Fin 3 → ℝ)) ⊆ intrinsicFrontier ℝ K → X.card ≤ 10 →
      minLights K (X : Set (Fin 3 → ℝ)) ≤ 7

end ExternalInputs

end FewLevelIllumination
