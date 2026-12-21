import Helmholtz.Data
import Helmholtz.Convexity
import Helmholtz.Geodesics
import Helmholtz.TwoTimes

/-!
Explicit external inputs to Sections 4 and 5. The predicates in this file
are goals or hypotheses, never declarations furnishing their own proofs.
Operators, energy cutoffs and compact observation regions are parameters.
The spectral functional calculus, the propagation estimate and the
geodesic inverse estimate remain proof obligations.
-/
noncomputable section
open Set MeasureTheory Filter Helmholtz.Data FourierTransform
open scoped Topology ContDiff

namespace Helmholtz.Interfaces

abbrev Pair := Plane × Plane
abbrev State := Lp (α := Plane) ℂ 2
abbrev Op := State →L[ℂ] State
abbrev Kernel := ℝ → Pair → ℂ

def RapidOn (K : Kernel) (S : Set Pair) : Prop :=
  (∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ z ∈ S, ContDiffAt ℝ ∞ (K h) z) ∧
  ∀ j N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ z ∈ S,
    ‖iteratedFDeriv ℝ j (K h) z‖ ≤ C * h ^ N

def RapidOperator (A : ℝ → Op) : Prop :=
  ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ), ‖A h‖ ≤ C * h ^ N

/-- Lemma 4.2. A fixed compact pair of spatial windows, bounded time
interval and energy support. Separated is evaluated on enlarged supports.
U and W are the uncut and doubly localised kernels for this family. -/
def PropagationBounds (U W : ℝ → ℝ → Pair → ℂ)
    (separated : ℝ → ℝ → Prop) (S : Set Pair) (T : ℝ) : Prop :=
  (∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ t : ℝ, |t| ≤ T → separated h t → ∀ z ∈ S,
    ContDiffAt ℝ ∞ (W h t) z) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ t : ℝ, |t| ≤ T →
    ∀ z : Pair, ‖U h t z‖ ≤ C / h ^ 2) ∧
  (∀ j N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ),
    ∀ t : ℝ, |t| ≤ T → separated h t → ∀ z ∈ S,
      ‖iteratedFDeriv ℝ j (W h t) z‖ ≤ C * h ^ N)

/-- Uniform smoothing estimates in (smoothing), including the common
ellipticity margin and the loss h^(-39(j-1)/40) at order j. -/
def Smoothing (m : ℝ → Plane → ℝ) : Prop :=
  (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ), ContDiff ℝ ∞ (m h) ∧
    ∀ x, c ≤ m h x ∧ m h x ≤ C) ∧
  (∀ α : ℝ, 0 < α → α < 1/2 → ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ),
    ∀ x y, ‖fderiv ℝ (m h) x - fderiv ℝ (m h) y‖ ≤ C * ‖x-y‖ ^ α) ∧
  ∀ j : ℕ, 1 ≤ j → ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ),
    ∀ x, ‖iteratedFDeriv ℝ j (m h) x‖ ≤ C * h ^ (-(39/40 : ℝ) * ((j : ℝ)-1))

def Hamilton (m : Plane → ℝ) (z : Pair) : Pair :=
  ((2 / m z.1) • z.2, (‖z.2‖^2 / (m z.1)^2) • gradient m z.1)

def Trajectory (m : Plane → ℝ) (z : Pair) (u : ℝ → Pair) : Prop :=
  u 0 = z ∧ ∀ t, HasDerivAt u (Hamilton m (u t)) t

/-- C¹ convergence on compact sets gives convergence of the Hamilton
fields on bounded momentum sets. The uniqueness requirement also covers
subsequences other than a prescribed reference subsequence. -/
def LimitUniqueness (m : ℝ → Plane → ℝ) : Prop :=
  ∀ (r : ℕ → ℝ) (a : Plane → ℝ), Tendsto r atTop (𝓝[>] 0) →
    ContDiff ℝ 1 a → (∀ x, 0 < a x) →
    (∀ K : Set Plane, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∀ x ∈ K, |m (r j) x - a x| + ‖fderiv ℝ (m (r j)) x - fderiv ℝ a x‖ < ε) →
    ∀ z : Pair, 0 < ‖z.2‖^2 / a z.1 → ∃! u : ℝ → Pair, Trajectory a z u

/-- Left quantization in Mathlib's cycles-per-unit convention. The second
branch is a pure spatial multiplier with no momentum cutoff. -/
def Cutoff (b : Kernel) (B : ℝ → Op) : Prop :=
  (∃ K : Set Plane, IsCompact K ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ),
    ContDiff ℝ ∞ (b h) ∧ ∀ z ∈ tsupport (b h), z.1 ∈ K) ∧
  (∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ),
    ∀ z, ‖iteratedFDeriv ℝ j (b h) z‖ ≤ C) ∧
  (((∃ K : Set Plane, IsCompact K ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ),
       ∀ z ∈ tsupport (b h), z.2 ∈ K) ∧
    (∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ f : State, ∀ᵐ x : Plane ∂volume,
      let g := fun ξ : Plane =>
        Complex.exp (((2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I) *
          b h (x, (2 * Real.pi * h) • ξ) * (𝓕 f) ξ
      Integrable g ∧ B h f x = ∫ ξ, g ξ)) ∨
   (∀ᶠ h in 𝓝[>] (0 : ℝ), (∀ z, b h z = b h (z.1, 0)) ∧
     ∀ f : State, ∀ᵐ x : Plane ∂volume, B h f x = b h (x,0) * f x))

def Represents (A : Op) (K : Pair → ℂ) : Prop :=
  ∀ f : State, (∃ R : ℝ, ∀ᵐ y : Plane ∂volume, R ≤ ‖y‖ → f y = 0) →
    ∀ᵐ x : Plane ∂volume, Integrable (fun y => K (x,y) * f y) ∧
      A f x = ∫ y, K (x,y) * f y

/-- One fixed enlargement applies simultaneously to the two phase
supports and the energy support. Spatial cutoffs are allowed. -/
def separatedAt (m : ℝ → Plane → ℝ) (Φ : ℝ → ℝ → Pair → Pair)
    (b d : Kernel) (χ : ℝ → ℝ) (ε h t : ℝ) : Prop :=
  ∀ z w : Pair, (∃ y ∈ tsupport (d h), dist z y < ε) →
    (∃ y ∈ tsupport (b h), dist w y < ε) →
    (∃ E ∈ tsupport χ, |‖z.2‖^2 / m h z.1 - E| < ε) →
      ε ≤ dist (Φ h t z) w

/-- Lemma 4.2, with the uncut operator family A supplied by the spectral
construction. A must be identified with exp(-itP/h) χ(P) separately.
Both kernel representatives are required to be continuous in space to
exclude changing their values on null sets. This is an input predicate. -/
def PropagationInput (m : ℝ → Plane → ℝ) (Φ : ℝ → ℝ → Pair → Pair)
    (A : ℝ → ℝ → Op) (U W : ℝ → ℝ → Pair → ℂ)
    (b d : Kernel) (B D : ℝ → Op) (χ : ℝ → ℝ) (S : Set Pair) (T ε : ℝ) : Prop :=
  Smoothing m ∧ LimitUniqueness m ∧
  (∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ z, Trajectory (m h) z (fun t => Φ h t z)) ∧
  ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ioi 0 ∧
  Cutoff b B ∧ Cutoff d D ∧ IsCompact S ∧ 0 < T ∧ 0 < ε ∧
  (∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ t : ℝ, |t| ≤ T →
    Continuous (U h t) ∧ Continuous (W h t) ∧ Represents (A h t) (U h t) ∧
    Represents ((B h).comp ((A h t).comp (ContinuousLinearMap.adjoint (D h)))) (W h t)) ∧
  PropagationBounds U W (separatedAt m Φ b d χ ε) S T

/-- A time that varies with h is allowed. A single fixed enlarged
support condition must hold eventually, for all derivative orders. -/
theorem separated_flow_rapid {U W : ℝ → ℝ → Pair → ℂ} {S : Set Pair}
    {T : ℝ} {sep : ℝ → ℝ → Prop} {t : ℝ → ℝ}
    (h : PropagationBounds U W sep S T)
    (ht : ∀ᶠ h in 𝓝[>] (0 : ℝ), |t h| ≤ T ∧ sep h (t h)) :
    RapidOn (fun h => W h (t h)) S := by
  constructor
  · filter_upwards [h.1, ht] with h hreg htime
    exact hreg _ htime.1 htime.2
  · intro j N
    obtain ⟨C, hc, hdec⟩ := h.2.2 j N
    refine ⟨C, hc, ?_⟩
    filter_upwards [hdec, ht] with h hd htime
    exact hd _ htime.1 htime.2

#print axioms separated_flow_rapid

/-- Positive-sign time transform including its exact normalisation. -/
def timeIntegral («ω» : ℝ → ℝ) (U : ℝ → ℝ → Pair → ℂ) (h E : ℝ) (z : Pair) : ℂ :=
  Helmholtz.TwoTimes.sample (2 * Real.pi * h) (fun t => («ω» t : ℂ) * U h t z) E

/-- Lemma 4.3 at a prescribed compact energy window J. χS denotes χ(E)S(E).
The spectral and propagation hypotheses are not conclusions of Fourier inversion. -/
def TimeInput (χ : ℝ → ℝ) (spectral U : ℝ → ℝ → Pair → ℂ) (J : Set ℝ) (S : Set Pair)
    (T : ℝ) : Prop :=
  let χS := fun (h E : ℝ) (z : Pair) => (χ E : ℂ) * spectral h E z
  ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ interior J ∧
  IsCompact J ∧ J ⊆ Ioi 0 ∧ IsCompact S ∧ 0 < T ∧
  ∃ «ω» : ℝ → ℝ, ContDiff ℝ ∞ «ω» ∧ HasCompactSupport «ω» ∧
    (∀ t, «ω» (-t) = «ω» t) ∧ (∀ t, |t| ≤ T → «ω» t = 1) ∧
    (∀ t, 2*T ≤ |t| → «ω» t = 0) ∧
    (∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ z ∈ S, Integrable (fun t => («ω» t : ℂ) * U h t z)) ∧
    (∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ E ∈ J, ∀ z ∈ S,
       ContDiffAt ℝ ∞ (χS h E - timeIntegral «ω» U h E) z) ∧
    (∀ j N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ E ∈ J, ∀ z ∈ S,
      ‖iteratedFDeriv ℝ j (χS h E - timeIntegral «ω» U h E) z‖ ≤ C * h ^ N) ∧
    (∀ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ E ∉ J, ∀ z ∈ S,
      ‖timeIntegral «ω» U h E z‖ ≤ C * h ^ N / (1 + |E|) ^ N)

/-- Lemma 4.4. Local operator estimate for the principal term.
A represents the quantization of the coarea integral multiplied by λ².
Construction and symbol regularity are separate obligations. -/
def ShortInput (TBC TBI A : ℝ → Op) : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ), ‖TBC h‖ ≤ C) ∧
  ∀ ν : ℝ, 0 < ν → ν < 1 → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ‖TBI h - A h‖ ≤ C * h ^ ν

/-- The portion of Lemma 4.8 needed by the finite iteration. The cutoff P
is common to all retained patches and is fixed before h tends to zero. -/
def LongPatch (T P : ℝ → Op) (K : Kernel) (w : Plane → ℝ) (γ : ℝ) : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ), ‖T h‖ ≤ C) ∧
  RapidOn K {z | w z.2 < w z.1 + 2 * γ} ∧
  RapidOperator (fun h => T h - (T h).comp (P h))

/-- Lines 1207–1233. Compactness turns positive local symbol products
into a strictly positive finite sum without changing their estimates. -/
theorem finite_cover {ι : Type*} {S : Set Pair} (hs : IsCompact S)
    (b : ι → Pair → ℝ) (hcont : ∀ i, Continuous (b i))
    (hn : ∀ i, ∀ z ∈ S, 0 ≤ b i z) (ok : ι → Prop)
    (h : ∀ z ∈ S, ∃ i, ok i ∧ 0 < b i z) :
    ∃ t : Finset ι, (∀ i ∈ t, ok i) ∧ ∀ z ∈ S, 0 < ∑ i ∈ t, b i z := by
  classical
  let U (i : {i // ok i}) : Set Pair := {z | 0 < b i.val z}
  have ho (i) : IsOpen (U i) := isOpen_lt continuous_const (hcont _)
  have cover : S ⊆ ⋃ i, U i := by
    intro z hz
    obtain ⟨i, hi, hp⟩ := h z hz
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hp⟩
  obtain ⟨t, ht⟩ := hs.elim_finite_subcover U ho cover
  refine ⟨t.image Subtype.val, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact j.property
  · intro z hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp (ht hz)
    obtain ⟨hj', hpos⟩ := mem_iUnion.mp hj
    exact Finset.sum_pos' (fun i _ => hn i z hz)
      ⟨j.val, Finset.mem_image_of_mem _ hj', hpos⟩

/-- Lemma 4.8 with the family of symbol products and long operators indexed
by i. Compact localisation and a single admissible annular cutoff are inputs. -/
theorem long_cover {ι : Type*} {S : Set Pair} (hs : IsCompact S)
    (b : ι → Pair → ℝ) (hcont : ∀ i, Continuous (b i))
    (hn : ∀ i, ∀ z ∈ S, 0 ≤ b i z)
    (T : ι → ℝ → Op) (P : ℝ → Op) (K : ι → Kernel) (w : Plane → ℝ)
    {c E τ : ℝ} (hc : 0 < c) (he : 0 < E) (ht : 0 < τ)
    (h : ∀ z ∈ S, ∃ i, LongPatch (T i) P (K i) w (c * E * τ ^ 2 / 2) ∧ 0 < b i z) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ t : Finset ι, (∀ i ∈ t, LongPatch (T i) P (K i) w γ) ∧
      ∀ z ∈ S, 0 < ∑ i ∈ t, b i z := by
  exact ⟨c * E * τ ^ 2 / 2, by positivity, finite_cover hs b hcont hn _ h⟩

/-- Lines 1224–1230. Allow a quantitative perturbation of the reference
meeting. The input bound is on the two errors combined. -/
theorem perturbed_meeting {w v a : ℝ → ℝ} {c E τ t d : ℝ}
    (hc : 0 < c) (he : 0 < E) (hτ : 0 < τ) (ht : τ ≤ t)
    (hv : ∀ x ∈ Icc (-t) t, HasDerivAt w (v x) x)
    (ha : ∀ x ∈ Icc (-t) t, HasDerivAt v (a x) x)
    (hl : ∀ x ∈ Icc (-t) t, 4 * c * E ≤ a x) (meet : w (-t) = w t)
    (err : |d - (w t - w 0)| ≤ c * E * τ ^ 2 / 2) :
    3 * (c * E * τ ^ 2 / 2) ≤ d := by
  have h₀ := Helmholtz.Geodesics.equal_endpoint_separation (hτ.le.trans ht) hv ha hl meet
  have h₁ : c * E * τ ^ 2 ≤ c * E * t ^ 2 := by gcongr
  linarith only [h₀, h₁, (abs_le.mp err).1]

/-- Abstract scalar estimate, prior to identifying its three arguments. -/
def RayBound (S : Set Medium) (incoming : Measure (ℝ × ℝ))
    (J : Medium → Contrast → Lp ℝ 2 incoming) (hnorm : Contrast → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n ∈ S, ∀ v : Contrast,
    (∀ᵐ x ∂(volume : Measure Plane), 1 ≤ ‖x‖ → v x = 0) →
      hnorm v ≤ C * ‖J n v‖

/-- Unit-time optical exponential map on the radially visible domain.
For the extended coefficient the motion is straight beyond the disk.
The boundary is a Euclidean circle in the exterior, with the same first
jet from the interior by C² regularity. -/
def SimpleDisc (a : Medium) (R : ℝ) : Prop :=
  1 ≤ R ∧ ContDiff ℝ 2 a.n ∧
  ∀ x ∈ Metric.closedBall (0 : Plane) R,
    ∃ (flow : Plane → ℝ → Pair) (expMap : Plane → Plane),
      (∀ v, Convexity.solution a x v (flow v) ∧
        (∀ u, Convexity.solution a x v u → u = flow v) ∧ expMap v = (flow v 1).1) ∧
      (∀ v, v ≠ 0 → ∃ t : ℝ, 0 < t ∧ R < ‖(flow v t).1‖) ∧
      (∀ y ∈ Metric.closedBall (0 : Plane) R, ∃! v : Plane,
        expMap v = y ∧ ∀ t ∈ Icc (0:ℝ) 1, ‖(flow v t).1‖ ≤ R) ∧
      (∀ v, (∀ t ∈ Icc (0:ℝ) 1, ‖(flow v t).1‖ ≤ R) →
        DifferentiableAt ℝ expMap v ∧ Function.Bijective (fderiv ℝ expMap v))

/-- The family in lines 226–233. Testing C² limits against functions
before bundling them as media ensures positivity is a condition on the
closure itself. Each of the finitely many derivative bounds uses M. -/
def SimpleFamily (S : Set Medium) : Prop :=
  (∃ (l : ℕ) (β M : ℝ), 0 < β ∧ β ≤ 1 ∧ 5 ≤ (l : ℝ)+β ∧ 0 < M ∧
    ∀ n ∈ S, ContDiff ℝ l n.n ∧
      (∀ j : ℕ, j ≤ l → ∀ x, ‖iteratedFDeriv ℝ j (fun y => n.n y - 1) x‖ ≤ M) ∧
      ∀ x y, ‖iteratedFDeriv ℝ l n.n x - iteratedFDeriv ℝ l n.n y‖ ≤ M * ‖x-y‖^β) ∧
  ∀ (r : ℕ → Medium) (g : Plane → ℝ), (∀ i, r i ∈ S) → ContDiff ℝ 2 g →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ j : ℕ, j ≤ 2 → ∀ x,
      ‖iteratedFDeriv ℝ j (r i).n x - iteratedFDeriv ℝ j g x‖ < ε) →
    ∃ n : Medium, n.n = g ∧ SimpleDisc n 1

def incomingWindow (b : ℝ) : Set (ℝ × ℝ) :=
  Ico 0 (2 * Real.pi * b) ×ˢ Ioo (-1) 1

def incomingMeasure (b : ℝ) : Measure (ℝ × ℝ) :=
  volume.restrict (incomingWindow b)

def radial (θ : ℝ) : Plane :=
  Real.cos θ • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
    Real.sin θ • EuclideanSpace.basisFun (Fin 2) ℝ 1

def entryVelocity (b : ℝ) (q : ℝ × ℝ) : Plane :=
  q.2 • radial (q.1 / b + Real.pi/2) -
    Real.sqrt (1 - q.2^2) • radial (q.1 / b)

abbrev Rays := Medium → (ℝ × ℝ) → ℝ → Pair
abbrev ExitTimes := Medium → (ℝ × ℝ) → ℝ

/-- Incoming s is arc length, η' is tangential momentum. Parameter t
is optical arc length. Requiring the first exit prevents repeated counting. -/
def OpticalRays (S : Set Medium) (b : ℝ) (u : Rays) (τ : ExitTimes) : Prop :=
  1 < b ∧ ∀ n ∈ S, SimpleDisc n b ∧
    ∀ q ∈ incomingWindow b,
      Convexity.solution n (b • radial (q.1/b)) (entryVelocity b q) (u n q) ∧
      0 < τ n q ∧ ‖(u n q (τ n q)).1‖ = b ∧
      (∀ t ∈ Ioo 0 (τ n q), ‖(u n q t).1‖ < b) ∧
      (∀ t ∈ Icc 0 (τ n q), n.n (u n q t).1 * ‖(u n q t).2‖^2 = 1)

def halfDensity (v : Contrast) (ξ : Plane) : ℝ :=
  ‖(𝓕 (Complex.ofRealCLM.compLp v : State)) ξ‖^2 /
    Real.sqrt (1 + (2 * Real.pi * ‖ξ‖)^2)

def negativeHalf (v : Contrast) : ℝ := Real.sqrt (∫ ξ, halfDensity v ξ)

/-- The inhomogeneous weight is bounded by one. Integrability rules out
the convention that a divergent Bochner integral has value zero. -/
theorem halfDensity_integrable (v : Contrast) : Integrable (halfDensity v) := by
  let g : State := 𝓕 (Complex.ofRealCLM.compLp v : State)
  have hi : Integrable (fun ξ => ‖g ξ‖^2) := (Lp.memLp g).norm.integrable_sq
  have hg : Measurable (fun ξ => g ξ) := (Lp.stronglyMeasurable g).measurable
  change Integrable (fun ξ => ‖g ξ‖^2 / Real.sqrt (1 + (2 * Real.pi * ‖ξ‖)^2))
  refine hi.mono_nonneg (Measurable.aestronglyMeasurable (by fun_prop)) ?_ ?_
  · filter_upwards with ξ
    exact div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  · filter_upwards with ξ
    have h : 1 ≤ Real.sqrt (1 + (2 * Real.pi * ‖ξ‖)^2) :=
      Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
    exact div_le_self (sq_nonneg _) h

/-- The integral must represent J for every measurable representative
of the zero extension, with an exceptional set allowed to depend on v. -/
def RayRepresentation (S : Set Medium) (b : ℝ) (u : Rays) (τ : ExitTimes)
    (J : Medium → Contrast → Lp ℝ 2 (incomingMeasure b)) : Prop :=
  ∀ n ∈ S, ∀ v : Contrast, (∀ᵐ x ∂(volume : Measure Plane), 1 ≤ ‖x‖ → v x = 0) →
    ∀ f : Plane → ℝ, Measurable f → (f =ᵐ[volume] (v : Plane → ℝ)) →
      ∀ᵐ q ∂incomingMeasure b,
        let g := fun t : ℝ => f (u n q t).1 / n.n (u n q t).1
        IntegrableOn g (Icc 0 (τ n q)) ∧ J n v q = ∫ t in Icc 0 (τ n q), g t

/-- Lemma 5.5 in incoming coordinates. The inverse estimate is the
last conjunct and remains to be derived by the normal operator method. -/
def RayInput (S : Set Medium) (b : ℝ) (u : Rays) (τ : ExitTimes)
    (J : Medium → Contrast → Lp ℝ 2 (incomingMeasure b)) : Prop :=
  SimpleFamily S ∧ OpticalRays S b u τ ∧ RayRepresentation S b u τ J ∧
  RayBound S (incomingMeasure b) J negativeHalf

#print axioms halfDensity_integrable

abbrev RaySample (S : Set Medium) :=
  {z : Medium × Contrast // z.1 ∈ S ∧ ∀ᵐ x ∂(volume : Measure Plane), 1 ≤ ‖x‖ → z.2 x = 0}

/-- Compactness argument of Lemma 5.5, lines 1665–1685. The functions
r and e are the H⁻¹ norms on the original and limit spaces. Tests P
and Q are normal-operator pairings. The assumptions distinguish the
compact estimate, uniform test bounds, subsequential convergence of
normalized samples, and the injectivity statement for limit objects. -/
theorem ray_bound_of_compactness {S : Set Medium} {b : ℝ}
    (J : Medium → Contrast → Lp ℝ 2 (incomingMeasure b))
    {Z I : Type*} (r : RaySample S → ℝ) (e : Z → ℝ)
    (P : RaySample S → I → ℝ) (Q : Z → I → ℝ)
    {C : ℝ} (_hc : 0 < C)
    (hpre : ∀ x : RaySample S, negativeHalf x.val.2 ^ 2 ≤
      C * (‖J x.val.1 x.val.2‖^2 + r x ^ 2))
    (htest : ∀ i, ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |P x i| ≤ K * ‖J x.val.1 x.val.2‖)
    (hcompact : ∀ x : ℕ → RaySample S, (∀ j, 0 < negativeHalf (x j).val.2) →
      ∃ (s : ℕ → ℕ) (z : Z), StrictMono s ∧
        Tendsto (fun j => r (x (s j)) / negativeHalf (x (s j)).val.2) atTop (𝓝 (e z)) ∧
        ∀ i, Tendsto (fun j => P (x (s j)) i / negativeHalf (x (s j)).val.2)
          atTop (𝓝 (Q z i)))
    (hinj : ∀ z, (∀ i, Q z i = 0) → e z = 0) :
    RayBound S (incomingMeasure b) J negativeHalf := by
  let p (x : RaySample S) := negativeHalf x.val.2
  let q (x : RaySample S) := ‖J x.val.1 x.val.2‖
  have hq (x : RaySample S) : 0 ≤ q x := norm_nonneg _
  by_contra hbad
  have hfail (j : ℕ) : ∃ x : RaySample S, ((j : ℝ)+1) * q x < p x := by
    by_contra! h
    refine hbad ⟨(j:ℝ)+1, by positivity, ?_⟩
    intro n hn v hv
    exact h ⟨(n,v), hn, hv⟩
  choose x hx using hfail
  have hp (j) : 0 < p (x j) :=
    lt_of_le_of_lt (mul_nonneg (by positivity : 0 ≤ (j:ℝ)+1) (hq (x j))) (hx j)
  have hlim : Tendsto (fun j => q (x j) / p (x j)) atTop (𝓝 0) := by
    refine squeeze_zero (fun j => div_nonneg (hq _) (hp j).le) ?_
      tendsto_one_div_add_atTop_nhds_zero_nat
    intro j
    exact (div_le_div_iff₀ (hp j) (by positivity)).mpr (by linarith only [hx j])
  obtain ⟨s, z, hs, hr, hpair⟩ := hcompact x hp
  have hsub : Tendsto (fun j => q (x (s j)) / p (x (s j))) atTop (𝓝 0) :=
    hlim.comp hs.tendsto_atTop
  have hz : e z = 0 := by
    apply hinj z
    intro i
    obtain ⟨K, _, hK⟩ := htest i
    have hzero : Tendsto (fun j => K * (q (x (s j)) / p (x (s j)))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hsub.const_mul K
    have ha : Tendsto (fun j => |P (x (s j)) i / p (x (s j))|) atTop (𝓝 0) := by
      refine squeeze_zero (fun j => abs_nonneg _) ?_ hzero
      intro j
      rw [abs_div, abs_of_pos (hp _), ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hK _) (hp _).le
    exact abs_eq_zero.mp (tendsto_nhds_unique (hpair i).abs ha)
  rw [hz] at hr
  have ht := ((hsub.pow 2).add (hr.pow 2)).const_mul C
  have hfalse : (1:ℝ) ≤ C * (0^2 + 0^2) := by
    refine ge_of_tendsto ht (Eventually.of_forall ?_)
    intro j
    let y := x (s j)
    change 1 ≤ C * ((q y / p y)^2 + (r y / p y)^2)
    rw [div_pow, div_pow, ← add_div, ← mul_div_assoc, le_div_iff₀ (pow_pos (hp (s j)) 2), one_mul]
    exact hpre y
  norm_num at hfalse

#print axioms ray_bound_of_compactness

#print axioms finite_cover
#print axioms long_cover
#print axioms perturbed_meeting

end Helmholtz.Interfaces
end
