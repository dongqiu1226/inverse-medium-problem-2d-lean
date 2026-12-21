import HourDifference

noncomputable section
namespace Helmholtz.Simple.Diff
open Helmholtz.Data Helmholtz.Nontrapping Helmholtz.P1S5Flow Helmholtz.Continuation
open MeasureTheory Metric FourierTransform

def major (l : ℕ) (y : Helmholtz.Data.Plane) := ‖kernel y‖ + ‖y‖^(l+1) * ‖kernel y‖
def cost (l : ℕ) := ∫ y : Helmholtz.Data.Plane, major l y

theorem major_int (l : ℕ) : Integrable (major l) :=
  kernel_integrable.norm.add ((𝓕 bump).integrable_pow_mul volume (l+1))

theorem cost_nonneg (l : ℕ) : 0 ≤ cost l :=
  integral_nonneg fun _ => by unfold major; positivity

theorem major_le {β : ℝ} (hb : 0 < β) (hb' : β ≤ 1) (l : ℕ) (y : Helmholtz.Data.Plane) :
    ‖kernel y‖ * ‖y‖ ^ ((l:ℝ)+β) ≤ major l y := by
  unfold major
  rw [mul_comm]
  rcases le_total ‖y‖ 1 with hy|hy
  · exact (mul_le_of_le_one_left (norm_nonneg _)
      (Real.rpow_le_one (norm_nonneg _) hy (by positivity))).trans
        (le_add_of_nonneg_right (by positivity))
  · refine le_trans ?_ (le_add_of_nonneg_left (norm_nonneg _))
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [← Real.rpow_natCast,Nat.cast_succ]
    exact Real.rpow_le_rpow_of_exponent_le hy (by linarith)

def integrand (f : Helmholtz.Data.Plane → ℂ) (x : Helmholtz.Data.Plane) (R : ℝ) (n j : ℕ) (y : Helmholtz.Data.Plane) :=
  kernel y * step f (R⁻¹ • y) n ((j:ℝ) • (R⁻¹ • y) + x)

theorem integrand_succ (f : Helmholtz.Data.Plane → ℂ) (x : Helmholtz.Data.Plane) (R : ℝ) (n j : ℕ) :
    integrand f x R (n+1) j = fun y =>
      integrand f x R n j y - integrand f x R n (j+1) y := by
  funext y
  simp only [integrand,step,mul_sub,Nat.cast_succ,add_smul,one_smul]
  rw [add_comm ((j:ℝ) • _) (R⁻¹ • y),add_assoc]

theorem integrand_zero (f : Helmholtz.Data.Plane → ℂ) (x : Helmholtz.Data.Plane) (R : ℝ) {j : ℕ} (hj : 0 < j) :
    integrand f x R 0 j = fun y => kernel y * shifted f x (R / j) y := by
  funext y
  simp only [integrand,step,shifted,smul_smul,div_eq_mul_inv,mul_inv_rev,inv_inv]

theorem int_step {f : Helmholtz.Data.Plane → ℂ} (hi : Integrable f) (x : Helmholtz.Data.Plane) {R : ℝ}
    (hr : 0 < R) (n j : ℕ) : Integrable (integrand f x R n j) := by
  induction n generalizing j with
  | zero =>
    rcases j with _|j
    · unfold integrand
      simpa [step] using kernel_integrable.mul_const (f x)
    · rw [integrand_zero f x R (Nat.succ_pos j)]
      exact blended_integrable hi x (by positivity)
  | succ n ih =>
    rw [integrand_succ]
    exact (ih j).sub (ih (j+1))

def average (f : Helmholtz.Data.Plane → ℂ) (x : Helmholtz.Data.Plane) (R : ℝ) (n j : ℕ) :=
  ∫ y, integrand f x R n j y

theorem avg_succ {f : Helmholtz.Data.Plane → ℂ} (hi : Integrable f) (x : Helmholtz.Data.Plane) {R : ℝ}
    (hr : 0 < R) (n j : ℕ) :
    average f x R (n+1) j = average f x R n j - average f x R n (j+1) := by
  unfold average
  rw [integrand_succ,integral_sub (int_step hi x hr n j) (int_step hi x hr n (j+1))]

def lowCost (u v : Medium) (R : ℝ) :=
  turn⁻¹ * ∫ ξ in ball (0:ℂ) (2*R), ‖mediumProfile u v ξ‖

theorem low_nonneg (u v : Medium) (R : ℝ) : 0 ≤ lowCost u v R :=
  mul_nonneg (by unfold turn; positivity) (integral_nonneg fun _ => norm_nonneg _)

theorem low_mono (u v : Medium) : Monotone (lowCost u v) := by
  intro r R h
  refine mul_le_mul_of_nonneg_left ?_ (by unfold turn; positivity)
  exact setIntegral_mono_set ((mass_integrable (profile_continuous u v) (2*R)).mono_set
    ball_subset_closedBall) (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (Filter.Eventually.of_forall fun _ hx => ball_subset_ball (by linarith : 2*r ≤ 2*R) hx)

theorem avg_pos_index (u v : Medium) (x : Helmholtz.Data.Plane) {R : ℝ} (hr : 0 < R)
    (n j : ℕ) (hj : 0 < j) :
    ‖average (mediumDifference u v) x R n j‖ ≤ 2^n * lowCost u v R := by
  induction n generalizing j with
  | zero =>
    rw [pow_zero,one_mul,average,integrand_zero _ _ _ hj]
    have hj' : (1:ℝ) ≤ j := by exact_mod_cast (Nat.succ_le_of_lt hj)
    exact (lowPart_mass u v x (R := R/j) (by positivity)).trans
      (low_mono u v (div_le_self hr.le hj'))
  | succ n ih =>
    rw [avg_succ (difference_integrable u v) x hr,pow_succ',mul_assoc,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (ih j hj) (ih (j+1) (Nat.succ_pos _)))

theorem avg_zero_index (u v : Medium) (x : Helmholtz.Data.Plane) {R : ℝ} (hr : 0 < R) (n : ℕ) :
    ‖mediumDifference u v x - average (mediumDifference u v) x R n 0‖ ≤
      2^n * lowCost u v R := by
  induction n with
  | zero =>
    simp only [average,integrand,step,Nat.cast_zero,zero_smul,zero_add,integral_mul_const,
      kernel_mass,one_mul,sub_self,norm_zero,pow_zero]
    exact low_nonneg _ _ _
  | succ n ih =>
    rw [avg_succ (difference_integrable u v) x hr,show ∀ a b c : ℂ, a - (b - c) = a - b + c from fun a b c => by ring,
      pow_succ',mul_assoc,two_mul]
    exact (norm_add_le _ _).trans (add_le_add ih (avg_pos_index u v x hr n 1 one_pos))

theorem avg_small {l : ℕ} {β ε R : ℝ} {u v : Medium}
    (hb : 0 < β) (hb' : β ≤ 1) (he : 0 ≤ ε) (hr : 0 < R)
    (hu : u ∈ regular l β ε) (hv : v ∈ regular l β ε) (x : Helmholtz.Data.Plane) :
    ‖average (mediumDifference u v) x R (l+1) 0‖ ≤
      2*ε * R^(-((l:ℝ)+β)) * cost l := by
  unfold cost average
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ((major_int l).const_mul _) (Filter.Eventually.of_forall ?_)
  intro y
  simp only [integrand,norm_mul,Nat.cast_zero,zero_smul,zero_add]
  refine (mul_le_mul_of_nonneg_left (pair_step hb hu hv _ _) (norm_nonneg _)).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
    Real.mul_rpow (by positivity) (norm_nonneg _),Real.inv_rpow hr.le,Real.rpow_neg hr.le]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (major_le hb hb' l y)
    (by positivity : 0 ≤ 2*ε * (R ^ ((l:ℝ)+β))⁻¹))
  ring

theorem taylorcut {l : ℕ} {β ε R : ℝ} {u v : Medium}
    (hb : 0 < β) (hb' : β ≤ 1) (he : 0 ≤ ε) (hr : 0 < R)
    (hu : u ∈ regular l β ε) (hv : v ∈ regular l β ε) :
    uniformError u v ≤ 2^(l+1) * lowCost u v R +
      2*ε * R^(-((l:ℝ)+β)) * cost l := by
  have h₁ := low_nonneg u v R
  have h₂ := cost_nonneg l
  apply uniform_of_pointwise (by positivity)
  intro x
  refine (le_trans ?_ (add_le_add (avg_zero_index u v x hr (l+1))
    (avg_small hb hb' he hr hu hv x)))
  exact norm_le_norm_sub_add _ _

end Helmholtz.Simple.Diff
end
