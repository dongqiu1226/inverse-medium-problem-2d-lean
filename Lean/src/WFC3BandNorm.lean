import WFC0Moment

/-! The norms entering Proposition 4.1 are taken on the actual difference
of media, using angular frequency 2πξ. In particular none of these integrals
can default to zero through failure of integrability. -/
noncomputable section
open Filter Set MeasureTheory Helmholtz.Data Helmholtz.Critical.WFC0
open scoped Real FourierTransform ContDiff SchwartzMap
namespace Helmholtz.Instability.Strip.Band

def diff (p m : Medium) (z : Plane) : ℂ := ((p.n z - m.n z : ℝ) : ℂ)
def density (p m : Medium) (ξ : Plane) := ‖𝓕 (diff p m) ξ‖^2
def angular (ξ : Plane) := ‖(2*π:ℝ) • ξ‖
def trunc (R : ℝ) : Plane → ℝ :=
  {ξ : Plane | angular ξ ≤ R}.indicator (fun ξ => (1+angular ξ^2)^(1/8:ℝ))
def negative (ξ : Plane) := (1+angular ξ^2)^(-(1/4:ℝ))
def normAt (p m : Medium) (w : Plane → ℝ) :=
  Real.sqrt (∫ ξ, w ξ ^ 2 * density p m ξ)

theorem angular_continuous : Continuous angular := by unfold angular; fun_prop

variable {p m : Medium}

theorem parseval (hp : ContDiff ℝ ∞ p.n) (hm : ContDiff ℝ ∞ m.n) :
    Integrable (density p m) volume ∧ (∫ ξ, density p m ξ) = energyError p m ^ 2 := by
  have hs : HasCompactSupport (diff p m) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Plane) 1)
    intro z hz
    rw [Metric.mem_closedBall,dist_zero_right]
    by_contra! h
    exact hz (by simp [diff,p.exterior z h.le,m.exterior z h.le])
  have hd : ContDiff ℝ ∞ (diff p m) := Complex.ofRealCLM.contDiff.comp (hp.sub hm)
  let f := hs.toSchwartzMap hd
  refine ⟨square_integrable (𝓕 f), (SchwartzMap.integral_norm_sq_fourier f).trans ?_⟩
  rw [energyError,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [p.l2_ae,m.l2_ae,Lp.coeFn_sub p.l2 m.l2] with z h₁ h₂ hz
  rw [real_inner_self_eq_norm_sq,hz,Pi.sub_apply,h₁,h₂]
  change ‖((p.n z - m.n z : ℝ) : ℂ)‖^2 = _
  rw [Complex.norm_real,show p.n z - 1 - (m.n z - 1) = p.n z - m.n z by ring]

theorem bounded_weight (hp : ContDiff ℝ ∞ p.n) (hm : ContDiff ℝ ∞ m.n)
    {w : Plane → ℝ} (hw : Measurable w) {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ ξ, |w ξ| ≤ D) :
    Integrable (fun ξ => w ξ^2 * density p m ξ) volume ∧
      normAt p m w ≤ D * energyError p m := by
  obtain ⟨hi,he⟩ := parseval hp hm
  have ha := hi.const_mul (D^2)
  have h (ξ : Plane) : w ξ^2 * density p m ξ ≤ D^2 * density p m ξ := by
    have hle := pow_le_pow_left₀ (abs_nonneg _) (hb ξ) 2
    rw [sq_abs] at hle
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have h' : Integrable (fun ξ => w ξ^2 * density p m ξ) volume := by
    refine ha.mono' ((hw.pow_const (2:ℕ)).aestronglyMeasurable.mul
      hi.aestronglyMeasurable) (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ w ξ ^ 2 * density p m ξ from mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact h ξ
  refine ⟨h', Real.sqrt_le_iff.mpr ⟨mul_nonneg hD (norm_nonneg _),?_⟩⟩
  have ht := integral_mono h' ha h
  rw [integral_const_mul,he,← mul_pow] at ht
  exact ht

theorem negative_bound (hp : ContDiff ℝ ∞ p.n) (hm : ContDiff ℝ ∞ m.n) :
    normAt p m negative ≤ energyError p m := by
  have hw : Measurable negative :=
    (measurable_const.add (angular_continuous.measurable.pow_const (2:ℕ))).pow_const _
  suffices normAt p m negative ≤ 1 * energyError p m by simpa using this
  refine (bounded_weight hp hm hw zero_le_one ?_).2
  intro ξ
  unfold negative
  rw [abs_of_nonneg (by positivity)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg (angular ξ)]) (by norm_num)

theorem trunc_bound (hp : ContDiff ℝ ∞ p.n) (hm : ContDiff ℝ ∞ m.n) (R : ℝ) :
    normAt p m (trunc R) ≤ (1+R^2)^(1/8:ℝ) * energyError p m := by
  have hw : Measurable (trunc R) :=
    ((measurable_const.add (angular_continuous.measurable.pow_const (2:ℕ))).pow_const
      (1/8:ℝ)).indicator (isClosed_le angular_continuous continuous_const).measurableSet
  refine (bounded_weight hp hm hw (by positivity) ?_).2
  intro ξ
  unfold trunc
  by_cases h : angular ξ ≤ R
  · rw [indicator_of_mem (show ξ ∈ {x : Plane | angular x ≤ R} from h),
      abs_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow (by positivity)
      (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) h 2) _) (by positivity)
  · rw [indicator_of_notMem (show ξ ∉ {x : Plane | angular x ≤ R} from h),abs_zero]
    positivity

#print axioms parseval
#print axioms bounded_weight
#print axioms negative_bound
#print axioms trunc_bound
end Helmholtz.Instability.Strip.Band
end
