import Helmholtz.WaveEnergy

/-!
FirstWave. Lemma 3.1, source/main.tex 573–623, in particular 594–606.
The window used below is quartic on the whole time interval. Both endpoint
jets vanish. It majorizes one on the middle third but need not be constant
there, so the velocity correction is estimated separately.

All time differentiations concern test curves. No time regularity of the
solution obtained by transposition is used. Frequencies ξ are in cycles
and ω = 2πξ is in radians.
-/
noncomputable section
open MeasureTheory Set FourierTransform
open scoped Real
namespace Helmholtz.WaveWindow.FirstWave

def s (T t : ℝ) := t / T
def q (T t : ℝ) := s T t * (1 + s T t)
def r (T t : ℝ) := 1 + 2 * s T t
def χ (T t : ℝ) := 81 * q T t ^ 2
def χ₁ (T t : ℝ) := 162 * q T t * r T t / T
def χ₂ (T t : ℝ) := 162 * (r T t ^ 2 + 2 * q T t) / T ^ 2

theorem window_derivatives (T t : ℝ) :
    HasDerivAt (χ T) (χ₁ T t) t ∧ HasDerivAt (χ₁ T) (χ₂ T t) t := by
  have hs : HasDerivAt (s T) (1 / T) t := (hasDerivAt_id' t).div_const T
  have hq : HasDerivAt (q T) (r T t / T) t := by
    convert! hs.mul (hs.const_add 1) using 1
    <;> simp only [q, r, Pi.mul_apply] <;> ring
  have hr : HasDerivAt (r T) (2 / T) t := by
    convert! (hs.const_mul 2).const_add 1 using 1
    <;> ring
  constructor
  · convert! (hq.pow 2).const_mul 81 using 1
    <;> simp only [χ, χ₁, Pi.pow_apply] <;> norm_num <;> ring
  · convert! (((hq.const_mul 162).mul hr).div_const T) using 1
    <;> simp only [χ₁, χ₂, Pi.mul_apply] <;> ring

theorem endpoint_jets {T : ℝ} (hT : 0 < T) :
    χ T (-T) = 0 ∧ χ T 0 = 0 ∧ χ₁ T (-T) = 0 ∧ χ₁ T 0 = 0 := by
  simp [χ, χ₁, q, s, neg_div, hT.ne']

/-- C. The derivative constants are uniform for every T ≥ 1. -/
theorem window_bounds {T t : ℝ} (hT : 1 ≤ T) (ht : t ∈ Icc (-T) 0) :
    0 ≤ χ T t ∧ χ T t ≤ 81 ∧ T * |χ₁ T t| ≤ 162 ∧ T * |χ₂ T t| ≤ 486 := by
  have hp : 0 < T := by linarith
  have hl : -1 ≤ s T t := (le_div_iff₀ hp).mpr (by simpa using ht.1)
  have hu : s T t ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht.2 hp.le
  have hq : |q T t| ≤ 1 := by
    rw [q, abs_mul, abs_of_nonpos hu, abs_of_nonneg (show 0 ≤ 1 + s T t by linarith)]
    nlinarith [sq_nonneg (s T t)]
  have hr : |r T t| ≤ 1 := abs_le.mpr (by unfold r; constructor <;> linarith)
  refine ⟨by unfold χ; positivity, ?_, ?_, ?_⟩
  · have he := pow_le_pow_left₀ (abs_nonneg _) hq 2
    rw [sq_abs] at he
    unfold χ
    linarith
  · rw [χ₁, abs_div, abs_of_pos hp, mul_div_cancel₀ _ hp.ne', abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 162)]
    exact (mul_le_of_le_one_right (by positivity) hr).trans
      (mul_le_of_le_one_right (by norm_num) hq)
  · have h : |r T t ^ 2 + 2 * q T t| ≤ 3 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
      linarith [pow_le_pow_left₀ (abs_nonneg _) hr 2]
    rw [χ₂, abs_div, abs_of_pos (pow_pos hp 2), abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 162), ← mul_div_assoc, div_le_iff₀ (pow_pos hp 2)]
    nlinarith [mul_le_mul_of_nonneg_left h hp.le, mul_le_mul_of_nonneg_left hT hp.le]

theorem middle_lower {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc (-2*T/3) (-T/3)) :
    1 ≤ χ T t := by
  have hl : -2/3 ≤ s T t := (le_div_iff₀ hT).mpr (by linarith [ht.1])
  have hu : s T t ≤ -1/3 := (div_le_iff₀ hT).mpr (by linarith [ht.2])
  have hq : 1/9 ≤ -q T t := by
    unfold q
    nlinarith [mul_le_mul_of_nonneg_left (show (1:ℝ)/3 ≤ 1 + s T t by linarith)
      (show 0 ≤ -s T t by linarith)]
  unfold χ
  nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/9) hq 2]

def ω (ξ : ℝ) := ((2 * π * ξ : ℝ) : ℂ)
def phase (ξ t : ℝ) := Complex.exp ((-Complex.I * ω ξ) * t)

theorem phase_deriv (ξ t : ℝ) :
    HasDerivAt (phase ξ) ((-Complex.I * ω ξ) * phase ξ t) t := by
  have h : HasDerivAt (phase ξ)
      (phase ξ t * ((-Complex.I * ω ξ) * ((1 : ℝ) : ℂ))) t :=
    ((hasDerivAt_id' t).ofReal_comp.const_mul (-Complex.I * ω ξ)).cexp
  rwa [Complex.ofReal_one, mul_one, mul_comm (phase ξ t)] at h

section Transform
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X] [CompleteSpace X]

def ft (T ξ : ℝ) (f : ℝ → X) :=
  ∫ t in Ioc (-T) 0, phase ξ t • f t

theorem ft_integrable {T : ℝ} (ξ : ℝ) {f : ℝ → X}
    (hf : ContinuousOn f (Icc (-T) 0)) :
    IntegrableOn (fun t => phase ξ t • f t) (Ioc (-T) 0) := by
  have hp : Continuous (phase ξ) :=
    continuous_iff_continuousAt.mpr fun t => (phase_deriv ξ t).continuousAt
  exact ((hp.continuousOn.smul hf).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

theorem ft_add {T : ℝ} (ξ : ℝ) {f g : ℝ → X}
    (hf : ContinuousOn f (Icc (-T) 0)) (hg : ContinuousOn g (Icc (-T) 0)) :
    ft T ξ (fun t => f t + g t) = ft T ξ f + ft T ξ g := by
  unfold ft
  simp only [smul_add]
  exact integral_add (ft_integrable ξ hf) (ft_integrable ξ hg)

/-- C. A genuine finite-interval integration by parts, including both endpoints. -/
theorem ft_derivative {T : ℝ} (hT : 0 < T) (ξ : ℝ) {f g : ℝ → X}
    (hf : ContinuousOn f (Icc (-T) 0)) (hg : ContinuousOn g (Icc (-T) 0))
    (hd : ∀ t ∈ Ioo (-T) 0, HasDerivAt f (g t) t)
    (hl : f (-T) = 0) (hr : f 0 = 0) :
    ft T ξ g = (Complex.I * ω ξ) • ft T ξ f := by
  let a := Complex.I * ω ξ
  let u := fun t => phase ξ t • f t
  let v := fun t => phase ξ t • g t
  have hp : Continuous (phase ξ) :=
    continuous_iff_continuousAt.mpr fun t => (phase_deriv ξ t).continuousAt
  have hu : ContinuousOn u (Icc (-T) 0) := hp.continuousOn.smul hf
  have hv : ContinuousOn v (Icc (-T) 0) := hp.continuousOn.smul hg
  have h0 : -T ≤ 0 := neg_nonpos.mpr hT.le
  have hder : ∀ t ∈ Ioo (-T) 0, HasDerivAt u (v t - a • u t) t := by
    intro t ht
    have h := (phase_deriv ξ t).smul (hd t ht)
    simpa only [a, u, v, neg_mul, neg_smul, mul_smul, sub_eq_add_neg, add_comm] using! h
  have hint : IntervalIntegrable (fun t => v t - a • u t) volume (-T) 0 :=
    (hv.sub (continuousOn_const.smul hu)).intervalIntegrable_of_Icc h0
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h0 hu hder hint
  have ivi : IntegrableOn v (Ioc (-T) 0) := ft_integrable ξ hg
  have hi : IntegrableOn (fun t => a • u t) (Ioc (-T) 0) := by
    have hc : ContinuousOn (fun t => a • u t) (Icc (-T) 0) := continuousOn_const.smul hu
    exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [intervalIntegral.integral_of_le h0, integral_sub ivi hi,
    integral_smul, show u 0 = 0 by simp [u, hr], show u (-T) = 0 by simp [u, hl],
    sub_zero] at h
  exact sub_eq_zero.mp h

def w (T : ℝ) (u : ℝ → X) (t : ℝ) := (χ T t : ℂ) • u t
def speed (T : ℝ) (u v : ℝ → X) (t : ℝ) :=
  (χ₁ T t : ℂ) • u t + (χ T t : ℂ) • v t
def force (T : ℝ) (u v F : ℝ → X) (t : ℝ) :=
  (χ₂ T t : ℂ) • u t + (χ₁ T t : ℂ) • v t +
  ((χ₁ T t : ℂ) • v t + (χ T t : ℂ) • F t)

theorem w_cont {T : ℝ} {u : ℝ → X} (hu : ContinuousOn u (Icc (-T) 0)) :
    ContinuousOn (w T u) (Icc (-T) 0) := by
  have hc : Continuous (fun t => (χ T t : ℂ)) := by unfold χ q s; fun_prop
  exact hc.continuousOn.smul hu

theorem speed_cont {T : ℝ} {u v : ℝ → X} (hu : ContinuousOn u (Icc (-T) 0))
    (hv : ContinuousOn v (Icc (-T) 0)) :
    ContinuousOn (speed T u v) (Icc (-T) 0) := by
  have hc : Continuous (fun t => (χ₁ T t : ℂ)) := by unfold χ₁ q r s; fun_prop
  exact (hc.continuousOn.smul hu).add (w_cont hv)

theorem force_cont {T : ℝ} {u v F : ℝ → X} (hu : ContinuousOn u (Icc (-T) 0))
    (hv : ContinuousOn v (Icc (-T) 0)) (hF : ContinuousOn F (Icc (-T) 0)) :
    ContinuousOn (force T u v F) (Icc (-T) 0) := by
  have hc : Continuous (fun t => (χ₁ T t : ℂ)) := by unfold χ₁ q r s; fun_prop
  have hd : Continuous (fun t => (χ₂ T t : ℂ)) := by unfold χ₂ q r s; fun_prop
  exact ((hd.continuousOn.smul hu).add (hc.continuousOn.smul hv)).add (speed_cont hv hF)

/-- C. The signs and frequency factors in the two derivative transforms. -/
theorem time_jets {T : ℝ} (hT : 0 < T) (ξ : ℝ) {u v z : ℝ → X}
    (hu : ContinuousOn u (Icc (-T) 0)) (hv : ContinuousOn v (Icc (-T) 0))
    (hz : ContinuousOn z (Icc (-T) 0))
    (du : ∀ t ∈ Ioo (-T) 0, HasDerivAt u (v t) t)
    (dv : ∀ t ∈ Ioo (-T) 0, HasDerivAt v (z t) t) :
    ft T ξ (speed T u v) = (Complex.I * ω ξ) • ft T ξ (w T u) ∧
    ft T ξ (force T u v z) = (-(ω ξ ^ 2)) • ft T ξ (w T u) := by
  obtain ⟨hl, hr, hl', hr'⟩ := endpoint_jets hT
  have d₁ : ∀ t ∈ Ioo (-T) 0, HasDerivAt (w T u) (speed T u v t) t := by
    intro t ht
    simpa only [w, speed, add_comm] using!
      (window_derivatives T t).1.ofReal_comp.smul (du t ht)
  have d₂ : ∀ t ∈ Ioo (-T) 0, HasDerivAt (speed T u v) (force T u v z t) t := by
    intro t ht
    obtain ⟨h, h'⟩ := window_derivatives T t
    have hd := (h'.ofReal_comp.smul (du t ht)).add (h.ofReal_comp.smul (dv t ht))
    convert hd using 1 <;> first | rfl | (unfold force; abel)
  have h₁ := ft_derivative hT ξ (w_cont hu) (speed_cont hu hv) d₁
    (by simp [w, hl]) (by simp [w, hr])
  have h₂ := ft_derivative hT ξ (speed_cont hu hv) (force_cont hu hv hz) d₂
    (by simp [speed, hl, hl']) (by simp [speed, hr, hr'])
  refine ⟨h₁, ?_⟩
  rw [h₂, h₁, smul_smul, show Complex.I * ω ξ * (Complex.I * ω ξ) = -(ω ξ ^ 2) by
    rw [show Complex.I * ω ξ * (Complex.I * ω ξ) = Complex.I ^ 2 * ω ξ ^ 2 by ring,
      Complex.I_sq, neg_one_mul]]

/-- C. F = v' + Pu. The transform contains the physical forcing
plus the two first-order terms and the second-order term. -/
theorem cutoff_identity {T : ℝ} (hT : 0 < T) (ξ : ℝ) {u v z P : ℝ → X}
    (hu : ContinuousOn u (Icc (-T) 0)) (hv : ContinuousOn v (Icc (-T) 0))
    (hz : ContinuousOn z (Icc (-T) 0)) (hP : ContinuousOn P (Icc (-T) 0))
    (du : ∀ t ∈ Ioo (-T) 0, HasDerivAt u (v t) t)
    (dv : ∀ t ∈ Ioo (-T) 0, HasDerivAt v (z t) t) :
    ft T ξ (w T P) - (ω ξ ^ 2) • ft T ξ (w T u) =
      ft T ξ (force T u v (fun t => z t + P t)) := by
  have he : force T u v (fun t => z t + P t) =
      (fun t => force T u v z t + w T P t) := by
    funext t
    simp only [force, w, smul_add, add_assoc]
  rw [he, ft_add ξ (force_cont hu hv hz) (w_cont hP),
    (time_jets hT ξ hu hv hz du dv).2, neg_smul, sub_eq_add_neg, add_comm]

/-- No boundedness of the spatial generator is needed. Its weak
tests are bounded scalar functionals on the individual data spaces. -/
theorem ft_test (A : X →L[ℂ] ℂ) {T : ℝ} (ξ : ℝ) {f : ℝ → X}
    (hf : ContinuousOn f (Icc (-T) 0)) :
    A (ft T ξ (w T f)) =
      ∫ t in Ioc (-T) 0, phase ξ t * ((χ T t : ℂ) * A (f t)) := by
  rw [ft, ← A.integral_comp_comm (ft_integrable ξ (w_cont hf))]
  apply integral_congr_ae
  filter_upwards with t
  simp only [w, map_smul, smul_eq_mul]

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedSpace ℝ G] [IsScalarTower ℝ ℂ G] [CompleteSpace G]

theorem test_transport (A : X →L[ℂ] ℂ) (B : G →L[ℂ] ℂ)
    {T : ℝ} (ξ : ℝ) {f : ℝ → X} {g : ℝ → G}
    (hf : ContinuousOn f (Icc (-T) 0)) (hg : ContinuousOn g (Icc (-T) 0))
    (he : ∀ t ∈ Icc (-T) 0, A (f t) = B (g t)) :
    A (ft T ξ (w T f)) = B (ft T ξ (w T g)) := by
  rw [ft_test A ξ hf, ft_test B ξ hg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [he t (Ioc_subset_Icc_self ht)]

/-- C. Lines 594–606. The spatial estimate is for a single graph
triple. Its hypotheses do not contain time data, the cutoff, its
derivatives or any estimate for a time transform. Tests with zero
right member can impose the required support conditions. -/
theorem single_frequency {I J : Type*}
    (A B : I → X →L[ℂ] ℂ) (D : J → X →L[ℂ] ℂ) (R : J → G →L[ℂ] ℂ)
    {T C : ℝ} (hT : 0 < T)
    (spatial : ∀ (k : ℝ) (x y : X) (d : G),
      (∀ i, A i x = B i y) → (∀ j, D j x = R j d) →
      ‖(Complex.I * (k : ℂ)) • x‖ ^ 2 + ‖d‖ ^ 2 ≤ C * ‖y - ((k : ℂ)^2) • x‖ ^ 2)
    {u v z P : ℝ → X} {p : ℝ → G}
    (hu : ContinuousOn u (Icc (-T) 0)) (hv : ContinuousOn v (Icc (-T) 0))
    (hz : ContinuousOn z (Icc (-T) 0)) (hP : ContinuousOn P (Icc (-T) 0))
    (hp : ContinuousOn p (Icc (-T) 0))
    (du : ∀ t ∈ Ioo (-T) 0, HasDerivAt u (v t) t)
    (dv : ∀ t ∈ Ioo (-T) 0, HasDerivAt v (z t) t)
    (weak : ∀ i, ∀ t ∈ Icc (-T) 0, A i (u t) = B i (P t))
    (grad : ∀ j, ∀ t ∈ Icc (-T) 0, D j (u t) = R j (p t)) (ξ : ℝ) :
    ‖ft T ξ (speed T u v)‖ ^ 2 + ‖ft T ξ (w T p)‖ ^ 2 ≤
      C * ‖ft T ξ (force T u v (fun t => z t + P t))‖ ^ 2 := by
  rw [(time_jets hT ξ hu hv hz du dv).1, ← cutoff_identity hT ξ hu hv hz hP du dv]
  exact spatial (2 * π * ξ) _ _ _
    (fun i => test_transport (A i) (B i) ξ hu hP (weak i))
    (fun j => test_transport (D j) (R j) ξ hu hp (grad j))

end Transform

section Parseval
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [InnerProductSpace ℝ X] [IsScalarTower ℝ ℂ X] [CompleteSpace X]

/-- Remaining normalization interface. There is no norm comparison
here. The two a.e. equations fix both sides of the L² transform. -/
def RepresentsTime (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [InnerProductSpace ℝ X] [IsScalarTower ℝ ℂ X] [CompleteSpace X] (T : ℝ) : Prop :=
  ∀ f : ℝ → X, ContinuousOn f (Icc (-T) 0) →
    ∃ u : Lp (α := ℝ) X 2,
      (∀ᵐ t : ℝ, u t = (Ioc (-T) 0).indicator f t) ∧
      (∀ᵐ ξ : ℝ, (𝓕 u : Lp (α := ℝ) X 2) ξ = ft T ξ f)

theorem l2_mass (u : Lp (α := ℝ) X 2) :
    ‖u‖ ^ 2 = ∫ t : ℝ, ‖u t‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using (L2.inner_def (𝕜 := ℝ) u u)

theorem parseval {T : ℝ} (rep : RepresentsTime X T)
    {f : ℝ → X} (hf : ContinuousOn f (Icc (-T) 0)) :
    Integrable (fun ξ => ‖ft T ξ f‖ ^ 2) ∧
    (∫ ξ, ‖ft T ξ f‖ ^ 2) = ∫ t in Ioc (-T) 0, ‖f t‖ ^ 2 := by
  obtain ⟨u, hu, hF⟩ := rep f hf
  have he : (fun ξ : ℝ => ‖(𝓕 u : Lp X 2 (volume : Measure ℝ)) ξ‖ ^ 2) =ᵐ[volume] fun ξ => ‖ft T ξ f‖ ^ 2 := by
    filter_upwards [hF] with ξ hξ
    rw [hξ]
  refine ⟨((Lp.memLp (𝓕 u)).norm.integrable_sq).congr he, ?_⟩
  rw [← integral_congr_ae he, ← l2_mass, Lp.norm_fourier_eq, l2_mass,
    ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards [hu] with t ht
  rw [ht]
  by_cases h : t ∈ Ioc (-T) 0 <;> simp [h]

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [InnerProductSpace ℝ G] [IsScalarTower ℝ ℂ G] [CompleteSpace G]

/-- C. The velocity, gradient and forcing can take values in two
different Hilbert spaces. No cutoff or observability estimate is used. -/
theorem integrate_frequency {T C : ℝ} (rx : RepresentsTime X T) (rg : RepresentsTime G T)
    {b F : ℝ → X} {d : ℝ → G}
    (hb : ContinuousOn b (Icc (-T) 0)) (hd : ContinuousOn d (Icc (-T) 0))
    (hF : ContinuousOn F (Icc (-T) 0))
    (h : ∀ ξ, ‖ft T ξ b‖ ^ 2 + ‖ft T ξ d‖ ^ 2 ≤ C * ‖ft T ξ F‖ ^ 2) :
    (∫ t in Ioc (-T) 0, ‖b t‖ ^ 2) + (∫ t in Ioc (-T) 0, ‖d t‖ ^ 2) ≤
      C * ∫ t in Ioc (-T) 0, ‖F t‖ ^ 2 := by
  obtain ⟨ib, eb⟩ := parseval rx hb
  obtain ⟨id', ed⟩ := parseval rg hd
  obtain ⟨iF, eF⟩ := parseval rx hF
  rw [← eb, ← ed, ← eF, ← integral_add ib id', ← integral_const_mul]
  exact integral_mono (ib.add id') (iF.const_mul C) h
end Parseval

section Estimates
variable {X G : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    [InnerProductSpace ℝ X] [InnerProductSpace ℝ G]

/-- Scalar constants are chosen independently of the curve and the time length. -/
def loss (L : ℝ) := 486 * L + 324
def cost (L C : ℝ) := (4 * C + 2) * loss L ^ 2

def duration (L C : ℝ) := max 1 (Real.sqrt (24 * cost L C))

theorem duration_spec (L C T : ℝ) (h : duration L C ≤ T) :
    1 ≤ T ∧ 24 * cost L C ≤ T^2 := by
  have ht : 1 ≤ T := (le_max_left 1 (Real.sqrt (24 * cost L C))).trans h
  exact ⟨ht, (Real.sqrt_le_iff.mp ((le_max_right 1 (Real.sqrt (24 * cost L C))).trans h)).2⟩

theorem two_squares {a b c : ℝ} (ha : 0 ≤ a) (h : a ≤ b+c) :
    a^2 ≤ 2*b^2 + 2*c^2 := by
  nlinarith [pow_le_pow_left₀ ha h 2, sq_nonneg (b-c)]

theorem cut_norm (c : ℝ) (x : X) : ‖(c : ℂ) • x‖ = |c| * ‖x‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]

/-- C. Both copies of χ' v are included, even if χ or v vanishes.
Only a spatial Poincaré bound for u is used. -/
theorem force_point {T t L : ℝ} (hT : 1 ≤ T) (hL : 0 ≤ L) (ht : t ∈ Icc (-T) 0)
    (u v F : ℝ → X) (p : ℝ → G) (hu : ‖u t‖ ≤ L * energy v p t) :
    T^2 * ‖force T u v F t‖^2 ≤
      2 * loss L ^ 2 * (energy v p t ^ 2 + T^2 * ‖F t‖^2) := by
  have hT' : 0 ≤ T := by linarith
  obtain ⟨a, b, c, d⟩ := window_bounds hT ht
  have he : 0 ≤ energy v p t := Real.sqrt_nonneg _
  have hv : ‖v t‖ ≤ energy v p t := by
    apply (sq_le_sq₀ (norm_nonneg _) he).mp
    rw [energy_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hM : 81 ≤ loss L := by unfold loss; linarith
  have hf : T * ‖force T u v F t‖ ≤
      loss L * energy v p t + loss L * (T * ‖F t‖) := by
    have h := norm_add_le ((χ₂ T t : ℂ) • u t + (χ₁ T t : ℂ) • v t)
      ((χ₁ T t : ℂ) • v t + (χ T t : ℂ) • F t)
    have h' := h.trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    simp only [cut_norm, abs_of_nonneg a] at h'
    apply (mul_le_mul_of_nonneg_left h' hT').trans
    have u' := mul_le_mul d hu (norm_nonneg _) (by norm_num)
    have v' := mul_le_mul c hv (norm_nonneg _) (by norm_num)
    have F' := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (b.trans hM) (norm_nonneg (F t))) hT'
    unfold loss at F' ⊢
    linarith only [u', v', F']
  have h := two_squares (mul_nonneg hT' (norm_nonneg _)) hf
  linarith only [h]

/-- C. The non-flat window requires the term involving χ' u. -/
theorem middle_point {T t L : ℝ} (hT : 1 ≤ T) (hL : 0 ≤ L)
    (ht : t ∈ Icc (-2*T/3) (-T/3)) (u v : ℝ → X) (p : ℝ → G)
    (hu : ‖u t‖ ≤ L * energy v p t) :
    T^2 * energy v p t ^ 2 ≤
      2*T^2 * (‖speed T u v t‖^2 + ‖w T p t‖^2) + 2 * loss L ^ 2 * energy v p t ^ 2 := by
  have hT' : 0 < T := by linarith
  have hlo := middle_lower hT' ht
  have ht' : t ∈ Icc (-T) 0 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hχ := (window_bounds hT ht').2.2.1
  have hc := (window_bounds hT ht').1
  have he : 0 ≤ energy v p t := Real.sqrt_nonneg _
  have hstep (x : X) : ‖x‖ ≤ ‖(χ T t : ℂ) • x‖ := by
    rw [cut_norm, abs_of_nonneg hc]
    exact le_mul_of_one_le_left (norm_nonneg _) hlo
  have hv : T*‖v t‖ ≤ T*‖speed T u v t‖ + loss L * energy v p t := by
    have e : (χ T t : ℂ) • v t = speed T u v t - (χ₁ T t : ℂ) • u t := by
      unfold speed
      abel
    have h := hstep (v t)
    rw [e] at h
    have h' := h.trans (norm_sub_le _ _)
    rw [cut_norm] at h'
    have hx := mul_le_mul hχ hu (norm_nonneg _) (by norm_num)
    have hL' : 162*L ≤ loss L := by unfold loss; linarith
    linarith only [mul_le_mul_of_nonneg_left h' hT'.le, hx,
      mul_le_mul_of_nonneg_right hL' he]
  have hp : ‖p t‖ ≤ ‖w T p t‖ := by
    rw [w, cut_norm, abs_of_nonneg hc]
    exact le_mul_of_one_le_left (norm_nonneg _) hlo
  have h₁ := two_squares (mul_nonneg hT'.le (norm_nonneg _)) hv
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hp 2) (sq_nonneg T)
  have h₃ := mul_nonneg (sq_nonneg T) (sq_nonneg ‖w T p t‖)
  conv_lhs => rw [energy_sq]
  linarith only [h₁, h₂, h₃]

/-- The original interval provides a majorant for the middle third. -/
theorem middle_mono {T : ℝ} (hT : 0 < T) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-T) 0)) (hg : ContinuousOn g (Icc (-T) 0))
    (hg₀ : ∀ t, 0 ≤ g t)
    (h : ∀ t ∈ Icc (-2*T/3) (-T/3), f t ≤ g t) :
    (∫ t in (-2*T/3)..(-T/3), f t) ≤ ∫ t in (-T)..0, g t := by
  have h₁ : -T ≤ -2*T/3 := by linarith
  have h₂ : -2*T/3 ≤ -T/3 := by linarith
  have h₃ : -T/3 ≤ 0 := by linarith
  have sub : Icc (-2*T/3) (-T/3) ⊆ Icc (-T) 0 := Icc_subset_Icc h₁ h₃
  have l := (hg.mono (Icc_subset_Icc le_rfl (h₂.trans h₃))).intervalIntegrable_of_Icc
    (μ := volume) h₁
  have m := (hg.mono sub).intervalIntegrable_of_Icc (μ := volume) h₂
  have r' := (hg.mono (Icc_subset_Icc (h₁.trans h₂) le_rfl)).intervalIntegrable_of_Icc
    (μ := volume) h₃
  have hh := intervalIntegral.integral_mono_on h₂
    ((hf.mono sub).intervalIntegrable_of_Icc (μ := volume) h₂) m h
  rw [← intervalIntegral.integral_add_adjacent_intervals (l.trans m) r',
      ← intervalIntegral.integral_add_adjacent_intervals l m]
  exact (hh.trans (le_add_of_nonneg_left
    (intervalIntegral.integral_nonneg_of_forall h₁ hg₀))).trans
    (le_add_of_nonneg_right (intervalIntegral.integral_nonneg_of_forall h₃ hg₀))

theorem combine {T C L Y U V E M : ℝ} (hC : 0 ≤ C)
    (hfreq : U ≤ C * V)
    (hcomm : T^2 * V ≤ 2 * loss L ^ 2 * (E + T^2 * Y^2))
    (hmid : T^2 * M ≤ 2*T^2 * U + 2 * loss L ^ 2 * E) :
    T^2 * M ≤ cost L C * (T^2 * Y^2 + E) := by
  unfold cost
  linarith only [hmid, mul_le_mul_of_nonneg_left hfreq (sq_nonneg T),
    mul_le_mul_of_nonneg_left hcomm hC, mul_nonneg (sq_nonneg (loss L))
      (mul_nonneg (sq_nonneg T) (sq_nonneg Y))]

end Estimates

section Observation
variable {X G : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [InnerProductSpace ℝ X] [IsScalarTower ℝ ℂ X] [CompleteSpace X]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [InnerProductSpace ℝ G] [IsScalarTower ℝ ℂ G] [CompleteSpace G]

/-- C. All real-time estimates on the original interval, including the
loss due to a varying cutoff in the observed subinterval. -/
theorem window_from_modes {T C L Y : ℝ} (hT : 1 ≤ T) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (rx : RepresentsTime X T) (rg : RepresentsTime G T)
    {u v F : ℝ → X} {p : ℝ → G}
    (hu : ContinuousOn u (Icc (-T) 0)) (hv : ContinuousOn v (Icc (-T) 0))
    (hp : ContinuousOn p (Icc (-T) 0)) (hF : ContinuousOn F (Icc (-T) 0))
    (poincare : ∀ t ∈ Icc (-T) 0, ‖u t‖ ≤ L * energy v p t)
    (mass : (∫ t in (-T)..0, ‖F t‖ ^ 2) ≤ Y^2)
    (modes : ∀ ξ, ‖ft T ξ (speed T u v)‖^2 + ‖ft T ξ (w T p)‖^2 ≤
      C * ‖ft T ξ (force T u v F)‖^2) :
    T^2 * middle T (energy v p) ≤ cost L C * (T^2 * Y^2 + full T (energy v p)) := by
  have ht : 0 < T := by linarith
  have h0 : -T ≤ 0 := neg_nonpos.mpr ht.le
  have he : ContinuousOn (energy v p) (Icc (-T) 0) :=
    ((hv.norm.pow 2).add (hp.norm.pow 2)).sqrt
  have e : ContinuousOn (fun t => energy v p t ^ 2) (Icc (-T) 0) := he.pow 2
  have f : ContinuousOn (fun t => ‖F t‖ ^ 2) (Icc (-T) 0) := hF.norm.pow 2
  have b : ContinuousOn (fun t => ‖speed T u v t‖ ^ 2) (Icc (-T) 0) :=
    (speed_cont hu hv).norm.pow 2
  have d : ContinuousOn (fun t => ‖w T p t‖ ^ 2) (Icc (-T) 0) := (w_cont hp).norm.pow 2
  have a : ContinuousOn (fun t => ‖force T u v F t‖ ^ 2) (Icc (-T) 0) :=
    (force_cont hu hv hF).norm.pow 2
  have ie := e.intervalIntegrable_of_Icc (μ := volume) h0
  have ib := b.intervalIntegrable_of_Icc (μ := volume) h0
  have id' := d.intervalIntegrable_of_Icc (μ := volume) h0
  have ia := a.intervalIntegrable_of_Icc (μ := volume) h0
  have iF := f.intervalIntegrable_of_Icc (μ := volume) h0
  have integrals :
      (∫ t in (-T)..0, ‖speed T u v t‖^2) + (∫ t in (-T)..0, ‖w T p t‖^2) ≤
      C * ∫ t in (-T)..0, ‖force T u v F t‖^2 := by
    simp only [intervalIntegral.integral_of_le h0]
    exact integrate_frequency rx rg (speed_cont hu hv) (w_cont hp) (force_cont hu hv hF) modes
  refine combine (T := T) (L := L) (Y := Y) (E := full T (energy v p)) hC integrals ?_ ?_
  · have h : (∫ t in (-T)..0, T^2 * ‖force T u v F t‖^2) ≤
        ∫ t in (-T)..0, 2 * loss L ^ 2 * (energy v p t ^ 2 + T^2 * ‖F t‖^2) := by
      exact intervalIntegral.integral_mono_on h0 (ia.const_mul _)
        ((ie.add (iF.const_mul _)).const_mul _)
        (fun t ht' => force_point hT hL ht' u v F p (poincare t ht'))
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ie (iF.const_mul _), intervalIntegral.integral_const_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left mass (sq_nonneg T))) (by positivity))
  · have h : (∫ t in (-2*T/3)..(-T/3), T^2 * energy v p t ^ 2) ≤
        ∫ t in (-T)..0, 2*T^2 * (‖speed T u v t‖^2 + ‖w T p t‖^2)
          + 2 * loss L ^ 2 * energy v p t ^ 2 := by
      refine middle_mono ht (continuousOn_const.mul e)
        ((continuousOn_const.mul (b.add d)).add (continuousOn_const.mul e))
        (fun t => by positivity) ?_
      intro t ht'
      have ht'' : t ∈ Icc (-T) 0 := ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
      exact middle_point hT hL ht' u v p (poincare t ht'')
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((ib.add id').const_mul _) (ie.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ib id'] at h
    exact h

/-- C. Lemma 3.1, lines 594–606. Select the time threshold from just the
spatial constants. The input equation is tested separately in space.
The window estimate and the oscillation hypothesis of terminal are both
derived. These curves describe the test class, not the transposed field. -/
theorem observe {I J : Type*}
    (A B : I → X →L[ℂ] ℂ) (D : J → X →L[ℂ] ℂ) (R : J → G →L[ℂ] ℂ)
    {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (spatial : ∀ (k : ℝ) (x y : X) (d : G),
      (∀ i, A i x = B i y) → (∀ j, D j x = R j d) →
      ‖(Complex.I * (k : ℂ)) • x‖ ^ 2 + ‖d‖ ^ 2 ≤ C * ‖y - ((k : ℂ)^2) • x‖ ^ 2)
    {T Y : ℝ} (hT : 1 ≤ T) (hbig : 24 * cost L C ≤ T^2) (hY : 0 ≤ Y)
    (rx : RepresentsTime X T) (rg : RepresentsTime G T)
    (u v z P : ℝ → X) (p p' : ℝ → G)
    (hu : ContinuousOn u (Icc (-T) 0)) (hv : ContinuousOn v (Icc (-T) 0))
    (hz : ContinuousOn z (Icc (-T) 0)) (hP : ContinuousOn P (Icc (-T) 0))
    (hp : ContinuousOn p (Icc (-T) 0))
    (du : ∀ t ∈ Ioo (-T) 0, HasDerivAt u (v t) t)
    (dv : ∀ t ∈ Ioo (-T) 0, HasDerivAt v (z t) t)
    (dp : ∀ t ∈ Ioo (-T) 0, HasDerivAt p (p' t) t)
    (weak : ∀ i, ∀ t ∈ Icc (-T) 0, A i (u t) = B i (P t))
    (grad : ∀ j, ∀ t ∈ Icc (-T) 0, D j (u t) = R j (p t))
    (poincare : ∀ t ∈ Icc (-T) 0, ‖u t‖ ≤ L * energy v p t)
    (green : ∀ t ∈ Ioo (-T) 0, inner ℝ (p t) (p' t) = inner ℝ (v t) (P t))
    (mass : (∫ t in (-T)..0, ‖z t + P t‖ ^ 2) ≤ Y^2) :
    energy v p 0 ^ 2 ≤ 6*T * Y^2 := by
  have ht : 0 < T := by linarith
  have hcost : 0 ≤ cost L C := by unfold cost; positivity
  have hF : ContinuousOn (fun t => z t + P t) (Icc (-T) 0) := hz.add hP
  have hE : ContinuousOn (energy v p) (Icc (-T) 0) :=
    ((hv.norm.pow 2).add (hp.norm.pow 2)).sqrt
  refine terminal ht hcost hbig _ hE ?_ ?_
  · refine energy_variation ht hY v z (fun t => z t + P t) p p' hv hp hF dv dp ?_ mass
    intro t ht'
    simpa only [add_sub_cancel_left] using green t ht'
  · exact window_from_modes hT hC hL rx rg hu hv hp hF poincare mass
      (single_frequency A B D R ht spatial hu hv hz hP hp du dv weak grad)

end Observation

#print axioms window_derivatives
#print axioms endpoint_jets
#print axioms window_bounds
#print axioms middle_lower
#print axioms phase_deriv
#print axioms ft_integrable
#print axioms ft_add
#print axioms ft_derivative
#print axioms w_cont
#print axioms speed_cont
#print axioms force_cont
#print axioms time_jets
#print axioms cutoff_identity
#print axioms ft_test
#print axioms test_transport
#print axioms single_frequency
#print axioms l2_mass
#print axioms parseval
#print axioms integrate_frequency
#print axioms duration_spec
#print axioms two_squares
#print axioms cut_norm
#print axioms force_point
#print axioms middle_point
#print axioms middle_mono
#print axioms combine
#print axioms window_from_modes
#print axioms observe

end Helmholtz.WaveWindow.FirstWave
end
