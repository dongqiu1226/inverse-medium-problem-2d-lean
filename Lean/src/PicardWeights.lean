import Mathlib

/- Global Picard iteration on a real Banach space. In the applications
the field is a bounded extension of a Hamiltonian vector field on an
energy surface. Constants are independent of the observation time. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Flow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem positive_integral_bound {g : ℝ → E} {K D t : ℝ}
    (hg : Continuous g) (hD : 0 ≤ D) (ht : 0 ≤ t)
    (h : ∀ s ∈ Icc 0 t, ‖g s‖ ≤ D*K*Real.exp (K*s)) :
    ‖∫ s in (0:ℝ)..t, g s‖ ≤ D*Real.exp (K*t) := by
  have hc : Continuous (fun s => D*K*Real.exp (K*s)) := by fun_prop
  have hv (s : ℝ) (_ : s ∈ uIcc 0 t) :
      HasDerivAt (fun x => D*Real.exp (K*x)) (D*K*Real.exp (K*s)) s := by
    simpa only [mul_one, mul_assoc, mul_comm, mul_left_comm] using
      (((hasDerivAt_id' s).const_mul K).exp.const_mul D)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hv (hc.intervalIntegrable 0 t)
  apply (intervalIntegral.norm_integral_le_integral_norm ht).trans
  apply (intervalIntegral.integral_mono_on ht (hg.norm.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _) h).trans
  rw [he,mul_zero,Real.exp_zero,mul_one]
  exact sub_le_self _ hD

theorem negative_integral_bound {g : ℝ → E} {K D t : ℝ}
    (hg : Continuous g) (hD : 0 ≤ D) (ht : t ≤ 0)
    (h : ∀ s ∈ Icc t 0, ‖g s‖ ≤ D*K*Real.exp (K*(-s))) :
    ‖∫ s in t..(0:ℝ), g s‖ ≤ D*Real.exp (K*(-t)) := by
  have hc : Continuous (fun s => D*K*Real.exp (K*(-s))) := by fun_prop
  have hv (s : ℝ) (_ : s ∈ uIcc t 0) :
      HasDerivAt (fun x => (-D)*Real.exp (K*(-x))) (D*K*Real.exp (K*(-s))) s := by
    simpa only [Pi.neg_apply, mul_neg, neg_mul, neg_neg, mul_one, mul_assoc, mul_comm, mul_left_comm] using
      ((((hasDerivAt_id' s).neg.const_mul K).exp).const_mul (-D))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hv (hc.intervalIntegrable t 0)
  apply (intervalIntegral.norm_integral_le_integral_norm ht).trans
  apply (intervalIntegral.integral_mono_on ht (hg.norm.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _) h).trans
  rw [he,neg_zero,mul_zero,Real.exp_zero,mul_one]
  linarith

theorem weighted_integral {g : ℝ → E} {K D : ℝ}
    (hg : Continuous g) (hD : 0 ≤ D) (t : ℝ)
    (h : ∀ s ∈ uIcc 0 t, ‖g s‖ ≤ D*K*Real.exp (K*|s|)) :
    ‖∫ s in (0:ℝ)..t, g s‖ ≤ D*Real.exp (K*|t|) := by
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]
    rw [uIcc_of_le ht] at h
    exact positive_integral_bound hg hD ht fun s hs => by
      simpa only [abs_of_nonneg hs.1] using h s hs
  · rw [abs_of_nonpos ht,intervalIntegral.integral_symm,norm_neg]
    rw [uIcc_of_ge ht] at h
    exact negative_integral_bound hg hD ht fun s hs => by
      simpa only [abs_of_nonpos hs.2] using h s hs

def step (F : E → E) (a : E) (X : ℝ → E) (t : ℝ) : E :=
  a + ∫ s in (0:ℝ)..t, F (X s)

theorem step_deriv {F : E → E} {X : ℝ → E} (hF : Continuous F)
    (hX : Continuous X) (a : E) (t : ℝ) : HasDerivAt (step F a X) (F (X t)) t := by
  have hc : Continuous (fun s => F (X s)) := hF.comp hX
  exact (intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 t) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add a

theorem step_cont {F : E → E} {X : ℝ → E} (hF : Continuous F)
    (hX : Continuous X) (a : E) : Continuous (step F a X) :=
  continuous_iff_continuousAt.mpr fun t => (step_deriv hF hX a t).continuousAt

theorem step_bound {F : E → E} {X Y : ℝ → E}
    (hF : Continuous F) (hX : Continuous X) (hY : Continuous Y)
    {K D : ℝ} (hD : 0 ≤ D)
    (hL : ∀ x y, ‖F x-F y‖ ≤ (K/2)*‖x-y‖)
    (a : E) (t : ℝ) (h : ∀ s ∈ uIcc 0 t, ‖X s-Y s‖ ≤ D*Real.exp (K*|s|)) (hK : 0 ≤ K) :
    ‖step F a X t - step F a Y t‖ ≤ (D/2)*Real.exp (K*|t|) := by
  have hx : Continuous (fun s => F (X s)) := hF.comp hX
  have hy : Continuous (fun s => F (Y s)) := hF.comp hY
  unfold step
  rw [add_sub_add_left_eq_sub,← intervalIntegral.integral_sub
    (hx.intervalIntegrable _ _) (hy.intervalIntegrable _ _)]
  apply weighted_integral (hx.sub hy) (by positivity)
  intro s hs
  exact ((hL _ _).trans (mul_le_mul_of_nonneg_left (h s hs)
    (by positivity : 0 ≤ K/2))).trans_eq (by ring)

def iterate (F : E → E) (a : E) : ℕ → ℝ → E
  | 0 => fun _ => a
  | j+1 => step F a (iterate F a j)

theorem iterate_cont {F : E → E} (hF : Continuous F) (a : E) (j : ℕ) :
    Continuous (iterate F a j) := by
  induction j with
  | zero => exact continuous_const
  | succ j ih => exact step_cont hF ih a

theorem iterate_incr {F : E → E} {K : ℝ} (hF : Continuous F)
    (hK : 1 ≤ K) (hL : ∀ x y, ‖F x-F y‖ ≤ (K/2)*‖x-y‖)
    (a : E) (j : ℕ) (t : ℝ) :
    ‖iterate F a (j+1) t - iterate F a j t‖ ≤
      ((1/2:ℝ)^j*‖F a‖)*Real.exp (K*|t|) := by
  have hK' : 0 ≤ K := zero_le_one.trans hK
  induction j generalizing t with
  | zero =>
    simp only [iterate,step,add_sub_cancel_left,pow_zero,one_mul]
    apply weighted_integral continuous_const (norm_nonneg _)
    intro s _
    have he : 1 ≤ Real.exp (K*|s|) := Real.one_le_exp_iff.mpr (by positivity)
    exact (le_mul_of_one_le_right (norm_nonneg _) hK).trans
      (le_mul_of_one_le_right (by positivity) he)
  | succ j ih =>
    have hb := step_bound hF (iterate_cont hF a (j+1)) (iterate_cont hF a j)
      (by positivity : 0 ≤ (1/2:ℝ)^j*‖F a‖) hL a t (fun s _ => ih s) hK'
    rw [pow_succ]
    exact hb.trans_eq (by ring)

#print axioms positive_integral_bound
#print axioms negative_integral_bound
#print axioms weighted_integral
#print axioms step_deriv
#print axioms step_cont
#print axioms step_bound
#print axioms iterate_cont
#print axioms iterate_incr
end Helmholtz.Flow
end
