-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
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

set_option maxSynthPendingDepth 3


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

namespace FewLevelIllumination.Paper

/-- **Theorem 1.1 (`\label{thm:four-level}`):** Every four-level `d`-polytope (`d ≥ 1`) with no
triangular two-face satisfies `I(K) ≤ 2^d`, with equality precisely for parallelotopes. -/
theorem theorem_1_1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hPoly : IsPolytope K) (hd : 1 ≤ affineDim K)
    (h4 : IsFourLevel K) (hNoTri : HasNoTriangularTwoFace K) :
    illuminationNumber K ≤ 2 ^ (affineDim K) ∧
      (illuminationNumber K = 2 ^ (affineDim K) ↔ IsParallelotope K) := by
  sorry

/-- **Theorem 1.2 (`\label{thm:height}`):** On a nonempty polytope `K` without triangular
two-faces, if an affine function `f` takes exactly `m` distinct values on the vertices of `K`,
then each of its two extreme faces has codimension at most `m - 1`, and the two extreme faces
coincide when `m = 1`. -/
theorem theorem_1_2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hPoly : IsPolytope K) (hKne : K.Nonempty)
    (hNoTri : HasNoTriangularTwoFace K) (f : E →ᵃ[ℝ] ℝ) {m : ℕ}
    (hm : (f '' {v | IsVertex K v}).ncard = m) :
    affineDim K - affineDim (minFace K f) ≤ m - 1 ∧
      affineDim K - affineDim (maxFace K f) ≤ m - 1 ∧
      (m = 1 → minFace K f = maxFace K f) := by
  sorry

/-- **Sharpness of Theorem 1.2 (Section 1 & Abstract):** For every `d` and `r ≤ d`, the explicit
sum `coordSum d r` of `r` coordinates on `[0, 1]^d` takes `r + 1` vertex values and attains
codimension `r` at both extreme faces. -/
theorem theorem_1_2_sharp {d r : ℕ} (hr : r ≤ d) :
    HasNoTriangularTwoFace (unitCube d) ∧
      (coordSum d r '' {v | IsVertex (unitCube d) v}).ncard = r + 1 ∧
      affineDim (unitCube d) - affineDim (minFace (unitCube d) (coordSum d r)) = r ∧
      affineDim (unitCube d) - affineDim (maxFace (unitCube d) (coordSum d r)) = r := by
  sorry

/-- **Section 5.3 Half-Width Gap (Abstract & Eq. (5.1)):** In a four-level `d`-polytope (`d ≥ 3`)
without triangular two-faces whose proper positive-dimensional faces satisfy Hadwiger's bound with
parallelotope equality, an unpaired facet whose normalized slack takes four vertex values
`0 < a < b < 1` with `1 / 2 ≤ b` forces `I(K) < 2^d` (so any putative non-parallelotope needing
`2^d` lights has `b < 1 / 2` at every unpaired facet). -/
theorem theorem_5_3_half_width_gap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hPoly : IsPolytope K) (hd : 3 ≤ affineDim K)
    (h4 : IsFourLevel K) (hNoTri : HasNoTriangularTwoFace K)
    (hIH : ∀ F, IsExposedFace K F → F ≠ K → 1 ≤ affineDim F →
      illuminationNumber F ≤ 2 ^ (affineDim F) ∧
        (illuminationNumber F = 2 ^ (affineDim F) ↔ IsParallelotope F))
    (t : E →ᵃ[ℝ] ℝ) (ht : t '' K = Set.Icc (0 : ℝ) 1)
    (hB : IsFacet K {x ∈ K | t x = 0})
    (hC_unpaired : ¬ IsFacet K {x ∈ K | t x = 1})
    {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1)
    (hvals : ∀ v, IsVertex K v → t v = 0 ∨ t v = a ∨ t v = b ∨ t v = 1)
    (hva : ∃ v, IsVertex K v ∧ t v = a) (hvb : ∃ v, IsVertex K v ∧ t v = b)
    (hge : (1 : ℝ) / 2 ≤ b) :
    illuminationNumber K < 2 ^ (affineDim K) := by
  sorry

/-- **Theorem 1.3 (`\label{thm:budget}`):** For every three-level `d`-polytope `K` (`d ≥ 2`)
other than a parallelotope, `I(K) ≤ 3 · 2^{d-2} + T_K / 2`, strictly whenever `T_K > 0`, and
sharply at `T_K = 0`. -/
theorem theorem_1_3 :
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
  sorry

/-- **Theorem 1.4 (`\label{thm:three}`):** Every three-level polytope of dimension `3` other than
a parallelotope can be illuminated by at most `7` directions (given published input
`[6, Corollary 1.4]`, stated explicitly as `TenPointIllumination3D`). -/
theorem theorem_1_4 (hD : TenPointIllumination3D)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hPoly : IsPolytope K) (hd : affineDim K = 3)
    (h3 : IsThreeLevel K) (hNotPar : ¬ IsParallelotope K) :
    illuminationNumber K ≤ 7 := by
  sorry

/-- **Corollary 1.5, unconditional triangle-budget branch (`\label{cor:budget-hadwiger}`):**
For every three-level `d`-polytope `K` (`d ≥ 2`) with `T_K ≤ 2^{d-1}`, `I(K) ≤ 2^d` with equality
precisely for parallelotopes (zero external inputs). -/
theorem corollary_1_5_budget
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hPoly : IsPolytope K) (hd : 2 ≤ affineDim K) (h3 : IsThreeLevel K)
    (hT : triangularTwoFaceCount K ≤ 2 ^ (affineDim K - 1)) :
    illuminationNumber K ≤ 2 ^ (affineDim K) ∧
      (illuminationNumber K = 2 ^ (affineDim K) ↔ IsParallelotope K) := by
  sorry

/-- **Corollary 1.5 (`\label{cor:budget-hadwiger}`):** For every three-level `d`-polytope `K`
(`d ≥ 2`) with either `T_K ≤ 2^{d-1}` or `d = 3`, `I(K) ≤ 2^d` with equality precisely for
parallelotopes; conditional on published input `[6, Corollary 1.4]` (`TenPointIllumination3D`)
for the `d = 3` branch. -/
theorem corollary_1_5 (hD : TenPointIllumination3D)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hPoly : IsPolytope K) (hd : 2 ≤ affineDim K) (h3 : IsThreeLevel K)
    (hcase : triangularTwoFaceCount K ≤ 2 ^ (affineDim K - 1) ∨ affineDim K = 3) :
    illuminationNumber K ≤ 2 ^ (affineDim K) ∧
      (illuminationNumber K = 2 ^ (affineDim K) ↔ IsParallelotope K) := by
  sorry

/-- **Theorem 1.6 (`\label{thm:classification}`):** Classification of positive-dimensional
three-level vertex-generated polytopes, plus the fact that every product
`[0, 1]^a × H^b × ∏_ℓ Z_{k_ℓ}` (`a + b + r ≥ 1`, `k_ℓ ≥ 3`) is a three-level polytope. -/
theorem theorem_1_6 :
    (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {K : Set E}, IsPolytope K → 1 ≤ affineDim K → IsThreeLevel K →
      List.TFAE
        [ IsVertexGenerated K,
          ∀ F, IsTwoFace K F → IsVertexGenerated F,
          ∀ F, IsTwoFace K F →
            IsAffineEquivSet F (unitCube 2) ∨
            IsAffineEquivSet F pentagonH ∨
            IsAffineEquivSet F (diagCubeQuotient 3),
          ∃ (a b : ℕ) (ks : List ℕ),
            1 ≤ a + b + ks.length ∧ (∀ k ∈ ks, 3 ≤ k) ∧
            IsAffineEquivSet K (vgProduct a b ks) ]) ∧
    (∀ (a b : ℕ) (ks : List ℕ), 1 ≤ a + b + ks.length → (∀ k ∈ ks, 3 ≤ k) →
      IsPolytope (vgProduct a b ks) ∧ IsThreeLevel (vgProduct a b ks)) := by
  sorry

/-- **Theorem 1.7 (`\label{thm:count}`):** Exact maximum pairwise antipodal cardinality and
illumination number of every vertex-generated three-level product `K ≃_aff [0, 1]^a × H^b × ∏ Z_{k_ℓ}`,
together with the `3 · 2^{d-2}` bound and exact equality characterization off parallelotopes. -/
theorem theorem_1_7 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a b : ℕ} {ks : List ℕ} (hne : 1 ≤ a + b + ks.length) (hks : ∀ k ∈ ks, 3 ≤ k)
    {K : Set E} (hK : IsAffineEquivSet K (vgProduct a b ks)) :
    affineDim K = a + 2 * b + (ks.map (fun k => k - 1)).sum ∧
      maxAntipodalCard K = illuminationNumber K ∧
      illuminationNumber K =
        2 ^ a * 3 ^ b * (ks.map (fun k => Nat.choose k (k / 2))).prod ∧
      (¬ IsParallelotope K →
        illuminationNumber K ≤ 3 * 2 ^ (affineDim K - 2) ∧
          (illuminationNumber K = 3 * 2 ^ (affineDim K - 2) ↔
            (b = 1 ∧ ks = []) ∨ (b = 0 ∧ (ks = [3] ∨ ks = [4])))) := by
  sorry

/-- **Theorem 1.8 (`\label{thm:strong}`):** If `K` is a three-level `d`-polytope (`d ≥ 1`) in
which every two-face whose vertices lie on two parallel lines is a parallelogram, then `K` is
affinely a product of segments, three-level polygons, and `Z_k` (`k ≥ 3`), every noncentrally
symmetric two-face splits off as a Cartesian factor, `I(K) ≤ 2^d` with equality iff `K` is a
parallelotope, and `I(K) ≤ 3 · 2^{d-2}` otherwise. -/
theorem theorem_1_8 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hPoly : IsPolytope K) (hd : 1 ≤ affineDim K) (h3 : IsThreeLevel K)
    (hPara : ∀ F, IsTwoFace K F → VerticesOnTwoParallelLines F → IsParallelogram F) :
    IsAffineProductOf IsThreeLevelFactor K ∧
      (∀ F, IsTwoFace K F → ¬ IsCentrallySymmetric F →
        ∃ (m : ℕ) (D : Set (Fin m → ℝ)),
          IsPolytope D ∧ D.Nonempty ∧ IsAffineEquivSet K (D ×ˢ F)) ∧
      (illuminationNumber K ≤ 2 ^ (affineDim K) ∧
        (illuminationNumber K = 2 ^ (affineDim K) ↔ IsParallelotope K)) ∧
      (¬ IsParallelotope K → illuminationNumber K ≤ 3 * 2 ^ (affineDim K - 2)) := by
  sorry

/-- **Theorem 1.9 (`\label{thm:light}`):** For a full-dimensional three-level `d`-polytope `K`
(`d ≥ 1`) and `Y = Q ⊔ P` with `Q ⊆ ∂K` independent in the compatibility graph and `P ⊆ V(K)`
transitively orientable:
(1) `m(Y) ≤ V_μ(Y)` for every interior Borel probability measure `μ`;
(2) `m(Y) ≤ |K + Y| / |K| ≤ 2^d`;
(3) `m(Y) = 2^d` iff `K` is a parallelotope and `V(K) ⊆ Y`;
(4) in particular, if `V(K) = Q ⊔ P` admits such a decomposition, then `I(K) ≤ 2^d` with equality
iff `K` is a parallelotope. -/
theorem theorem_1_9 {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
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
  sorry

/-- **Theorem 1.10 (`\label{thm:bases}`):** In dimension `d ≥ 1`, the open orthants of any two
linear coordinate systems pair bijectively with nonempty intersections respecting opposites.
In particular, any two full-dimensional parallelotopes in `ℝ^d` are simultaneously illuminated
by `2^d` directions occurring in opposite pairs. -/
theorem theorem_1_10 {d : ℕ} (hd : 1 ≤ d) :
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
  sorry

/-- **Theorem 1.11 (`\label{thm:maxima}`):** For `d ≥ 3`, `m ≥ 1`, and prescribed vertex counts
`d + 1 ≤ N_i ≤ 3 · 2^{d-2}`, over full-dimensional `d`-polytopes `P_i` with `N_i` vertices and
a full-dimensional `d`-parallelotope `Q`:
`max I(P_1, ..., P_m) = ∑ N_i` and `max I(Q, P_1, ..., P_m) = 2^d + ∑ N_i - (d + 1)`,
with the same `P_1, ..., P_m` attaining both maxima for a suitable parallelotope `Q`. -/
theorem theorem_1_11 {d m : ℕ} (hd : 3 ≤ d) (hm : 1 ≤ m)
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
  sorry

/-- **Theorem 1.12 (`\label{thm:sections}`):** Three-section illumination theorem: if a
`(p + 1)`-dimensional convex body `K` (`p ≥ 1`) has facet `B = {φ = 0}`, opposite supporting face
`C = {φ = 1}`, and intermediate parallel section `M = {φ = h}` (`0 < h < 1`), with all extreme
points of `K` lying in `B ∪ M ∪ C`, universal orthant illumination on `B` and `M`, and
`I(C) ≤ 2^{dim C}` with equality only for parallelotopes, then `I(K) ≤ 2^{p+1}` with equality
precisely for parallelotopes. -/
theorem theorem_1_12 {p : ℕ} (hp : 1 ≤ p) {K : Set (Fin (p + 1) → ℝ)}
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
  sorry

/-- **Corollary 3.5 (`\label{cor:plane}`):** A planar convex body times `k` unit segments can be
illuminated by one light in each open orthant of any given linear coordinates on its direction
space. -/
theorem corollary_3_5 {k : ℕ} {P : Set (Fin 2 → ℝ)}
    (hP : IsConvexBody P) (hPdim : affineDim P = 2)
    (A : Module.Basis (Fin (affineDim (P ×ˢ unitCube k))) ℝ
      (Module.Dual ℝ (vectorSpan ℝ (P ×ˢ unitCube k)))) :
    ∃ f : (Fin (affineDim (P ×ˢ unitCube k)) → Bool) → ((Fin 2 → ℝ) × (Fin k → ℝ)),
      (∀ s, f s ∈ openOrthantSub A s) ∧
      Illuminates (P ×ˢ unitCube k) (Set.range f) := by
  sorry

/-- **Proposition 3.6 (`\label{prop:three-level-tf}`):** Every three-level polytope `K` of
dimension `d ≥ 1` with no triangular two-face satisfies `I(K) ≤ 2^d`, with equality precisely
for parallelotopes. -/
theorem proposition_3_6 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hPoly : IsPolytope K) (hd : 1 ≤ affineDim K)
    (h3 : IsThreeLevel K) (hNoTri : HasNoTriangularTwoFace K) :
    illuminationNumber K ≤ 2 ^ (affineDim K) ∧
      (illuminationNumber K = 2 ^ (affineDim K) ↔ IsParallelotope K) := by
  sorry

/-- **Corollary 5.1 (`\label{cor:contact}`):** On a nonempty polytope `K` without triangular
two-faces and a nonnegative affine function `z` vanishing on `C = minFace K z` whose first
positive vertex value is normalized to `1` (`∃ v ∈ V(K), z v = 1` and
`∀ v ∈ V(K), 0 < z v → 1 ≤ z v`), every exposed face `L` of the depth-1 section `R` under the
shifted affine quotient projection `π(x) = W.mkQ (x - p₀)` lifts to an exposed face `F` of `K`
with at least `affineDim L + 2` distinct vertex values of `z`. -/
theorem corollary_5_1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hPoly : IsPolytope K) (hKne : K.Nonempty)
    (hNoTri : HasNoTriangularTwoFace K) (z : E →ᵃ[ℝ] ℝ)
    (hz0 : ∀ x ∈ K, 0 ≤ z x)
    {p₀ : E} (hp₀ : p₀ ∈ minFace K z)
    (hC0 : ∀ x ∈ minFace K z, z x = 0)
    (hmin1 : (∃ v, IsVertex K v ∧ z v = 1) ∧ ∀ v, IsVertex K v → 0 < z v → 1 ≤ z v) :
    let W := vectorSpan ℝ (minFace K z)
    letI : IsClosed (W : Set E) := Submodule.isClosed_of_finiteDimensional W
    let π : E → E ⧸ W := fun x => W.mkQ (x - p₀)
    let R : Set (E ⧸ W) := {q | ∃ x ∈ K, z x = 1 ∧ π x = q}
    ∀ L : Set (E ⧸ W), IsExposedFace R L →
      let F : Set E := {x ∈ K | (z x = 0 ∧ x ∈ minFace K z) ∨
        (0 < z x ∧ ∃ q ∈ L, π x = z x • q)}
      IsExposedFace K F ∧ affineDim L + 2 ≤ (z '' {v | IsVertex F v}).ncard := by
  sorry

end FewLevelIllumination.Paper
