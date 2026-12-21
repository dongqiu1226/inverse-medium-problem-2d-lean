import Mathlib
import Helmholtz.Graf
import Helmholtz.Profiles

/-!
# Use the same entire family in the two steps of Section 3

This file supplies the missing quantifier link between solving at every
spatial frequency and approximating at real wave numbers. A model
contains data for an observability problem and angular truncation. Its
fields never assert the existence of a Branch or a Fourier-ball bound.
-/

noncomputable section
namespace Helmholtz.Continuation
open MeasureTheory Helmholtz.Bessel InnerProductSpace FourierTransform

section Wave

/-- Inputs to Lemma 3.1 uniform in ξ. Z₆ is the larger solution space,
Z its restriction to the ball used in products and approximations.
C, S, B and E are bounds for observability, slicing, multiplication by
the coefficient, and the elliptic lifting, respectively. -/
structure WaveModel (D Y X Z₆ Z Q R : Type*)
    [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Z₆] [NormedSpace ℂ Z₆]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [AddCommGroup Q] [Module ℂ Q] [AddCommGroup R] [Module ℂ R]
    (evalX : Z → ℂ → ℂ) (datum : ℂ → ℂ → ℂ) (A T : ℝ) where
  W : D →ₗ[ℂ] Y
  J : D →ₗ[ℂ] X
  H : ℂ → X
  dualData : ℂ → X
  extract : Y → ℝ → X
  lap : X →ₗ[ℂ] Q
  N : X →L[ℂ] X
  incl : X →ₗ[ℂ] Q
  r : X →ₗ[ℂ] R
  lap₆ : Z₆ →ₗ[ℂ] R
  N₆ : Z₆ →ₗ[ℂ] R
  lift : (X × X) →L[ℂ] Z₆
  cut : Z₆ →L[ℂ] Z
  μ : Measure ℝ
  ν : Measure ℂ
  finiteDisk : IsFiniteMeasure ν
  disk : ∀ᵐ x ∂ν, ‖x‖ ≤ 7
  normRep : ∀ ξ, ‖H ξ‖ ^ 2 = ∫ x, ‖datum ξ x‖ ^ 2 ∂ν
  C : ℝ
  S : ℝ
  B : ℝ
  E : ℝ
  time : 0 ≤ T
  support : ∀ᵐ t ∂μ, |t| ≤ T
  nonneg : 0 ≤ C ∧ 0 ≤ S ∧ 0 ≤ B ∧ 0 ≤ E
  harmonic : ∀ ξ, HarmonicOnNhd (datum ξ) Set.univ → lap (H ξ) = 0
  dualBound : ∀ ξ, ‖dualData ξ‖ ≤ ‖H ξ‖
  traceEq : ∀ ξ, SameDisk (evalX (cut (lift (H ξ, 0)))) (datum ξ)
  cutBound : ∀ x, ‖cut x‖ ≤ ‖x‖
  scale : E * (1+B) * (1+S*C) * Real.sqrt (ν.real Set.univ) ≤ A
  window : ∃ r c : ℝ, 1 ≤ r ∧ r^2 = T ∧ 0 ≤ c ∧ 2*(4*c+1) ≤ r^2 ∧
    2*(4*c+1)*r ≤ C ∧ ∀ φ : D,
      ∃ (e : ℝ) (u : Lp (α := ℝ) (PiLp 2 (fun _ : Fin 3 => X)) 2)
        (f : Lp (α := ℝ) X 2),
        ‖J φ‖ ≤ e ∧ ‖f‖ ≤ ‖W φ‖ ∧
        r*e ≤ 2*‖u‖ + r^2*‖W φ‖ ∧
        ‖𝓕 u‖ ≤ c * (‖𝓕 f‖ + (‖W φ‖ + e/r))
  slices : ∀ p : Y, Integrable (extract p) μ ∧
    (∫ t, ‖extract p t‖ ∂μ) ≤ S * ‖p‖
  tests : Set (Q →ₗ[ℂ] ℂ)
  separate : ∀ {x y : Q}, (∀ ψ ∈ tests, ψ x = ψ y) → x = y
  test : ℂ → (Q →ₗ[ℂ] ℂ) → D
  evalWave : ∀ (z : ℂ) (ψ : Q →ₗ[ℂ] ℂ), ψ ∈ tests → ∀ p : Y,
    inner ℂ p (W (test z ψ)) = ψ (lap (timeTransform μ (extract p) z)) +
      (Complex.I * z)^2 * ψ (incl (N (timeTransform μ (extract p) z)))
  evalEndpoint : ∀ (ξ z : ℂ) (ψ : Q →ₗ[ℂ] ℂ), ψ ∈ tests →
    inner ℂ (dualData ξ) (J (test z ψ)) = (Complex.I*z) * ψ (incl (N (H ξ)))
  coefficient : ∀ x, ‖N x‖ ≤ B * ‖x‖
  interior : ∀ x y, lap x = incl y →
    lap₆ (lift (x,y)) = r y ∧ N₆ (lift (x,y)) = r (N x) ∧
    ‖lift (x,y)‖ ≤ E * (‖x‖ + ‖y‖)

variable {D Y X Z₆ Z Q R : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Z₆] [NormedSpace ℂ Z₆]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [AddCommGroup Q] [Module ℂ Q] [AddCommGroup R] [Module ℂ R]

variable {evalX : Z → ℂ → ℂ} {datum : ℂ → ℂ → ℂ} {A T : ℝ}

/-- Lines 594–606. Here r = √T, e is the terminal energy, u collects
the time derivative and two spatial derivatives of the cut-off solution,
and f is the cut-off forcing. The lower bound on the middle third and
the frequency estimate with commutator terms are inputs. -/
theorem WaveModel.terminal (w : WaveModel D Y X Z₆ Z Q R evalX datum A T)
    (φ : D) : ‖w.J φ‖ ≤ w.C * ‖w.W φ‖ := by
  obtain ⟨r, c, hr, _, hc, hlarge, hcost, hwindow⟩ := w.window
  obtain ⟨e, u, f, hj, hf, hmid, hfreq⟩ := hwindow φ
  have hr' : 0 < r := zero_lt_one.trans_le hr
  have he := (norm_nonneg _).trans hj
  have hd := div_nonneg he hr'.le
  have hforce : ‖w.W φ‖ ≤ r^2 * ‖w.W φ‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hr)
  have hu : ‖u‖ ≤ c * (2 * (r^2 * ‖w.W φ‖ + e/r)) := by
    apply (time_plancherel u f hfreq).trans
    exact mul_le_mul_of_nonneg_left (by linarith only [hf, hd, hforce]) hc
  have hres : r * e ≤ (4*c+1) * (r^2 * ‖w.W φ‖ + e/r) := by
    linarith only [hmid, hu, hd]
  exact hj.trans ((absorb_energy hr' he hlarge hres).trans
    (mul_le_mul_of_nonneg_right hcost (norm_nonneg _)))

#print axioms WaveModel.terminal

/-- Lines 612–617. Evaluate the transposition identity on the
exponential tests and use separation of distributions. The two test
evaluations are required separately for arbitrary right sides. -/
theorem WaveModel.weak (w : WaveModel D Y X Z₆ Z Q R evalX datum A T)
    (ξ : ℂ) (p : Y)
    (hp : ∀ φ, inner ℂ p (w.W φ) = inner ℂ (w.dualData ξ) (w.J φ))
    (z : ℂ) :
    w.lap (timeTransform w.μ (w.extract p) z) -
      z ^ 2 • w.incl (w.N (timeTransform w.μ (w.extract p) z)) =
      (Complex.I * z) • w.incl (w.N (w.H ξ)) := by
  apply w.separate
  intro ψ hψ
  have h := hp (w.test z ψ)
  rw [w.evalWave z ψ hψ p, w.evalEndpoint ξ z ψ hψ,
    mul_pow, Complex.I_sq, neg_one_mul, neg_mul, ← sub_eq_add_neg] at h
  rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact h

#print axioms WaveModel.weak

/-- The bound from line 693 also holds in the weighted Hilbert norm
with its actual disk mass. The support of ν need only lie in B̅₇. -/
theorem WaveModel.spatial_norm (w : WaveModel D Y X Z₆ Z Q R evalX datum A T)
    (hdat : datum = H₁ ∨ datum = H₂) (ξ : ℂ) :
    ‖w.H ξ‖ ≤ Real.sqrt (w.ν.real Set.univ) * amplitude ξ := by
  letI : IsFiniteMeasure w.ν := w.finiteDisk
  have hh (x : ℂ) (hx : ‖x‖ ≤ 7) : ‖datum ξ x‖ ≤ amplitude ξ := by
    rcases hdat with h | h
    · rw [h]
      exact (harmonic_growth ξ x hx).1
    · rw [h]
      exact (harmonic_growth ξ x hx).2
  have ha : 0 ≤ amplitude ξ := (Real.exp_pos _).le
  have hm : 0 ≤ w.ν.real Set.univ := ENNReal.toReal_nonneg
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [w.normRep, mul_pow, Real.sq_sqrt hm]
  calc
    _ ≤ ∫ _x : ℂ, (amplitude ξ)^2 ∂w.ν := by
      refine integral_mono_of_nonneg ?_ (integrable_const _) ?_
      · filter_upwards with x
        exact sq_nonneg _
      · filter_upwards [w.disk] with x hx
        exact (sq_le_sq₀ (norm_nonneg _) ha).mpr (hh x hx)
    _ = _ := by rw [integral_const, smul_eq_mul]

#print axioms WaveModel.spatial_norm

/-- An admissible solution is on the larger ball. It is chosen before
the measurement frequency t and truncation order M. -/
def WaveModel.Solution (w : WaveModel D Y X Z₆ Z Q R evalX datum A T)
    (ξ : ℂ) (U : ℂ → Z₆) : Prop :=
  Differentiable ℂ U ∧ U 0 = w.lift (w.H ξ,0) ∧
  (∀ z : ℂ, w.lap₆ (U z) - z ^ 2 • w.N₆ (U z) = 0) ∧
  ∀ z : ℂ, ‖U z‖ ≤ A * (1+‖z‖)^3 * Real.exp (T * |z.im|) * amplitude ξ

/-- Select a single solution family from the wave model,
uniform for all truncation orders. -/
theorem WaveModel.family (w : WaveModel D Y X Z₆ Z Q R evalX datum A T)
    (hdat : datum = H₁ ∨ datum = H₂) :
    ∃ U : ℂ → ℂ → Z₆, ∀ ξ, w.Solution ξ (U ξ) := by
  have hex (ξ : ℂ) : ∃ u, w.Solution ξ u := by
    obtain ⟨hc, hs, hb, he⟩ := w.nonneg
    have hhar : HarmonicOnNhd (datum ξ) Set.univ := by
      rcases hdat with h | h
      · rw [h]
        exact (harmonic_pair ξ).1
      · rw [h]
        exact (harmonic_pair ξ).2
    have hamp : w.E * (1+w.B) * (1+w.S*w.C) * ‖w.H ξ‖ ≤ A * amplitude ξ := by
      calc
        _ ≤ w.E * (1+w.B) * (1+w.S*w.C) *
              (Real.sqrt (w.ν.real Set.univ) * amplitude ξ) :=
          mul_le_mul_of_nonneg_left (w.spatial_norm hdat ξ) (by positivity)
        _ ≤ _ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right w.scale (Real.exp_pos _).le
    obtain ⟨u, hu, hu0, heq, hg⟩ :=
      entire_solution w.W w.J (w.H ξ) (w.dualData ξ) w.extract w.lap w.N w.incl
        w.r w.lap₆ w.N₆ w.lift w.μ w.time w.support hc hs hb he
        (w.harmonic ξ hhar) (w.dualBound ξ) w.terminal w.slices (w.weak ξ)
        w.coefficient w.interior
    refine ⟨u, hu, hu0, heq, ?_⟩
    intro z
    calc
      _ ≤ _ := hg z
      _ = (w.E * (1+w.B) * (1+w.S*w.C) * ‖w.H ξ‖) *
          ((1+‖z‖)^3 * Real.exp (T * |z.im|)) := by ring
      _ ≤ (A * amplitude ξ) * ((1+‖z‖)^3 * Real.exp (T * |z.im|)) :=
        mul_le_mul_of_nonneg_right hamp (by positivity)
      _ = _ := by ring
  exact ⟨fun ξ => Classical.choose (hex ξ), fun ξ => Classical.choose_spec (hex ξ)⟩

#print axioms WaveModel.family
end Wave


/-- The angular ingredients of lines 637–659. F is the free-field
space, G the density space and Z the small-ball solution space.
Only the norm of the source enters the estimates. Each truncation
must represent the exact error as a sum of modes. -/
structure AngularModel (F G Z : Type*) [NormedAddCommGroup F]
    [NormedAddCommGroup G] [NormedAddCommGroup Z]
    (ξ : ℂ) (U : Z) (V : G → Z) (α K k A P C L : ℝ) where
  s : ℝ
  v : F
  T : F → Z
  I : G → F
  H : ℝ → ℕ → ℂ
  hH : HankelData H k C
  source : ‖s‖ ≤ A * (1+k)^3 * ‖amplitude ξ‖
  factor : U = T v
  total : ∀ g, V g = T (I g)
  elliptic : ∀ g, ‖T v - T (I g)‖ ≤ L * (1+k)^3 * ‖v - I g‖
  truncation : ∀ N : ℕ, 1 ≤ (N : ℝ) → 16 * K ≤ (N : ℝ) →
    ∃ (g : G) (tail : ℕ → F),
      ‖g‖ ≤ P * Real.sqrt (2 * (N : ℝ) + 1) *
        (1 + (N : ℝ) / (2 * α * K)) ^ N * ‖s‖ ∧
      v - I g = ∑' i, tail i ∧
      ∀ (i : ℕ) (d : ℝ), 0 ≤ d →
        (∀ x y : ℝ, 0 ≤ x → x ≤ 9/8 → 4 ≤ y → y ≤ 5 →
          ‖J ((N+1+i : ℕ) : ℤ) (k*x) * H (k*y) (N+1+i)‖ ≤ d) →
        ‖tail i‖ ≤ P * ‖s‖ * d

section Assembly

open Metric

variable {D Y X Z₆ Z Q R F G : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Z₆] [NormedSpace ℂ Z₆]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [AddCommGroup Q] [Module ℂ Q] [AddCommGroup R] [Module ℂ R]
  [NormedAddCommGroup F] [CompleteSpace F] [NormedAddCommGroup G]

/-- The angular construction is available for every solution of the
wave model obeying the displayed bounds, at every real t in the band. -/
def Prepared (F₀ : Type*) [NormedAddCommGroup F₀]
    {evalX : Z → ℂ → ℂ} {datum : ℂ → ℂ → ℂ} {A T : ℝ}
    (w : WaveModel D Y X Z₆ Z Q R evalX datum A T)
    (W : ℝ → G → Z) (α K A₀ P C L : ℝ) : Prop :=
  ∀ (ξ : ℂ) (u : ℂ → Z₆), w.Solution ξ u →
    ∀ t ∈ Set.Icc (α*K) K,
      Nonempty (AngularModel F₀ G Z ξ (w.cut (u t)) (W t) α K t A₀ P C L)

/-- Lines 687–696. Fix the solution once, and use its restriction
for the entire function, its value at zero, and every real approximation. -/
theorem build_branch
    {evalX : Z → ℂ → ℂ} {datum : ℂ → ℂ → ℂ} {W : ℝ → G → Z}
    {α K A T A₀ P C L : ℝ}
    (hα : 0 < α) (hK : 0 < K) (ha₀ : 0 ≤ A₀) (hp : 0 ≤ P)
    (hc : 0 ≤ C) (hl : 0 ≤ L)
    (w : WaveModel D Y X Z₆ Z Q R evalX datum A T)
    (hdat : datum = H₁ ∨ datum = H₂)
    (prep : Prepared F w W α K A₀ P C L) :
    ∃ U : ℂ → ℂ → Z, Branch U W α K A (grafConstant α A₀ P C L) T grafDecay ∧
      ∀ ξ, SameDisk (evalX (U ξ 0)) (datum ξ) := by
  obtain ⟨u, hu⟩ := w.family hdat
  refine ⟨fun ξ z => w.cut (u ξ z), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro ξ
    exact w.cut.differentiable.comp (hu ξ).1
  · intro ξ z
    exact (w.cutBound _).trans ((hu ξ).2.2.2 z)
  · intro ξ M hm h16 t ht
    obtain ⟨m⟩ := prep ξ (u ξ) (hu ξ) t ht
    have h := graf_approximation m.s (amplitude ξ) m.v (w.cut (u ξ t)) m.T m.I (W t)
      hα hK ht.1 ht.2 ha₀ hp hc hl m.hH m.source m.factor m.total m.elliptic m.truncation
    have hw : 0 ≤ amplitude ξ := (Real.exp_pos _).le
    simpa only [Real.norm_eq_abs, abs_of_nonneg hw] using h.2.2 M hm h16
  · intro ξ
    change SameDisk (evalX (w.cut (u ξ 0))) (datum ξ)
    rw [(hu ξ).2.1]
    exact w.traceEq ξ

#print axioms build_branch


/-- Proposition 3.3 from the two wave problems and their angular
ingredients. This statement needs no independent existence, real-band
bound, circle bound or holomorphy hypothesis on the interpolated scalar. -/
theorem fourier_ball_from_models
    {W V : ℝ → G → Z} {e : ℝ → ℝ}
    (q : ℂ → ℂ) (evalX : Z → ℂ → ℂ) (P : Z →L[ℂ] Z →L[ℂ] ℂ)
    {α K₀ K Y₀ A A₀ P₀ C L D₀ T : ℝ}
    (hα : 0 < α) (hα' : α < 1) (hk₀ : 0 < K₀) (hk : K₀ ≤ K)
    (hy : 0 ≤ Y₀) (ha : 0 ≤ A) (ha₀ : 0 ≤ A₀) (hp : 0 ≤ P₀)
    (hc : 0 ≤ C) (hl : 0 ≤ L) (hd : 0 ≤ D₀)
    (hq : IntegrableOn q (ball (0 : ℂ) 1))
    (hE : IntegrableOn e (Set.Icc (α*K) K)) (he : ∀ t, 0 ≤ e t)
    (w₁ : WaveModel D Y X Z₆ Z Q R evalX H₁ A T)
    (w₂ : WaveModel D Y X Z₆ Z Q R evalX H₂ A T)
    (prep₁ : Prepared F w₁ W α K A₀ P₀ C L)
    (prep₂ : Prepared F w₂ V α K A₀ P₀ C L)
    (reprP : ∀ u v, P u v =
      ∫ x in ball (0 : ℂ) 1, q x * evalX u x * evalX v x)
    (dual : ∀ u v, ‖P u v‖ ≤ D₀ * Y₀ * ‖u‖ * ‖v‖)
    (measured : ∀ t ∈ Set.Icc (α*K) K, ∀ g h : G,
      ‖P (W t g) (V t h)‖ ≤ D₀ * e t * ‖g‖ * ‖h‖) :
    let B := grafConstant α A₀ P₀ C L
    FourierBallBound (halfBall (angularFourier q)) K (bandMean e (α*K) K) Y₀
      (onset K₀ (profileRate T B))
      (ballCost (profileCost A B D₀ grafDecay)
        (dataRate (weightRate α) (grafDecay/2) (profileRate T B)))
      (1/16) := by
  obtain ⟨u, left, hu⟩ := build_branch hα (hk₀.trans_le hk) ha₀ hp hc hl w₁ (Or.inl rfl) prep₁
  obtain ⟨v, right, hv⟩ := build_branch hα (hk₀.trans_le hk) ha₀ hp hc hl w₂ (Or.inr rfl) prep₂
  have hb := (grafConstant_bounds (α := α) (C := C) (L := L) ha₀ hp).1.le
  exact fourier_ball_from_fields q evalX P hα hα' hk₀ hk hy ha hb hd w₁.time
    grafDecay_pos hq hE he left right hu hv reprP dual measured

#print axioms fourier_ball_from_models


open Helmholtz2D.Radius

/-- Corollary 3.1, lines 735–747, for a general fixed band fraction.
The constants are chosen first. The cutoff K, error, two media models
and angular constructions may then vary under the uniform estimates. -/
theorem small_from_models {α K₀ Ymax A A₀ P₀ C L D₀ T : ℝ}
    (hα : 0 < α) (hα' : α < 1) (hk₀ : 0 < K₀)
    (hymax : 0 ≤ Ymax) (ha : 0 ≤ A) (ha₀ : 0 ≤ A₀) (hp : 0 ≤ P₀)
    (hc : 0 ≤ C) (hl : 0 ≤ L) (hd : 0 ≤ D₀) (ht : 0 ≤ T) :
    ∃ M d d' C₁ : ℝ, 1 < M ∧ 0 < d ∧ 0 < d' ∧ 0 < C₁ ∧
      ∀ (K δ Y₀ : ℝ) (e : ℝ → ℝ) (q : ℂ → ℂ) (evalX : Z → ℂ → ℂ)
        (P : Z →L[ℂ] Z →L[ℂ] ℂ) (W V : ℝ → G → Z)
        (w₁ : WaveModel D Y X Z₆ Z Q R evalX H₁ A T)
        (w₂ : WaveModel D Y X Z₆ Z Q R evalX H₂ A T),
      K₀ ≤ K → 0 < δ → 0 ≤ Y₀ → Y₀ ≤ Ymax →
      IntegrableOn q (ball (0 : ℂ) 1) →
      IntegrableOn e (Set.Icc (α*K) K) → (∀ t, 0 ≤ e t) →
      bandMean e (α*K) K ≤ δ →
      Prepared F w₁ W α K A₀ P₀ C L → Prepared F w₂ V α K A₀ P₀ C L →
      (∀ u v, P u v = ∫ x in ball (0 : ℂ) 1, q x * evalX u x * evalX v x) →
      (∀ u v, ‖P u v‖ ≤ D₀ * Y₀ * ‖u‖ * ‖v‖) →
      (∀ t ∈ Set.Icc (α*K) K, ∀ g h : G,
        ‖P (W t g) (V t h)‖ ≤ D₀ * e t * ‖g‖ * ‖h‖) →
      M * K ≤ radius K δ →
      halfBall (angularFourier q) (2 * d * radius K δ) ≤
        C₁ * Real.exp (-(d' * radius K δ)) := by
  let B := grafConstant α A₀ P₀ C L
  have hb : 0 ≤ B := (grafConstant_bounds (α := α) (C := C) (L := L) ha₀ hp).1.le
  have hcost := (profile_constants ha hb hd ht grafDecay_pos).1
  have hstart : 0 ≤ onset K₀ (profileRate T B) :=
    (by norm_num : (0 : ℝ) ≤ 16).trans (le_max_left _ _)
  obtain ⟨M, d, d', C₁, hM, hd₁, hd₂, hC₁, hsmall⟩ :=
    corollary_small hk₀ hstart
      (ballCost_pos hcost (dataRate (weightRate α) (grafDecay/2) (profileRate T B)))
      (by norm_num : (0 : ℝ) < 1/16) hymax
  refine ⟨M, d, d', C₁, hM, hd₁, hd₂, hC₁, ?_⟩
  intro K δ Y₀ e q evalX P W V w₁ w₂ hk hδ hy hyy hq hE he hmean prep₁ prep₂
    reprP dual measured hbig
  have hball := fourier_ball_from_models q evalX P hα hα' hk₀ hk hy ha ha₀ hp hc hl hd
    hq hE he w₁ w₂ prep₁ prep₂ reprP dual measured
  exact hsmall K δ _ Y₀ (halfBall (angularFourier q)) hk hδ hmean hyy
    (fun _ _ _ hle => halfBall_mono (continuous_angularFourier hq) hle) hball hbig

#print axioms small_from_models

end Assembly
end Helmholtz.Continuation
end

