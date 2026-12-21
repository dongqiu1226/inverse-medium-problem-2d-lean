import Helmholtz.P1S6Decay

/-! Section 6. The transverse bound states and the whole-line adjoint identity. -/
noncomputable section
open scoped ContDiff
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

structure Regular (f : ℝ → ℝ) : Prop extends Decays f where
  d : Decays (deriv f)

variable {f g : ℝ → ℝ} {q : ℝ}

theorem Regular.lower_decay (hf : Regular f) (q : ℝ) : Decays (lower q f) :=
  hf.d.add (hf.toDecays.drift q)

theorem Regular.raise_decay (hf : Regular f) (q : ℝ) : Decays (raise q f) :=
  hf.d.neg.add (hf.toDecays.drift q)

theorem ground_pos (q y : ℝ) : 0 < ground q y := Real.exp_pos _

theorem ground_mono (hq : 0 ≤ q) {y z : ℝ} (hy : |y| ≤ |z|) :
    ground q z ≤ ground q y :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (Real.log_le_log (Real.cosh_pos y) (Real.cosh_le_cosh.mpr hy)) (neg_nonpos.mpr hq))

theorem ground_regular (hq : 0 < q) : Regular (ground q) := by
  have h : Decays (ground q) := by
    refine ⟨ground_smooth _, q,hq,Real.exp (q * Real.log 2),
      (Real.exp_pos _).le,fun y => ?_⟩
    have he : Real.exp |y| ≤ 2 * Real.cosh y := by
      rw [← Real.cosh_abs, Real.cosh_eq]
      linarith [Real.exp_pos (-|y|)]
    have hl := Real.log_le_log (Real.exp_pos _) he
    rw [Real.log_exp, Real.log_mul (by norm_num) (Real.cosh_pos _).ne'] at hl
    rw [abs_of_pos (ground_pos _ _),ground,← Real.exp_add,Real.exp_le_exp]
    nlinarith
  refine ⟨h,?_⟩
  rw [show deriv (ground q) = (fun y => -q * rho y * ground q y) from
    funext (fun y => (ground_derivative q y).deriv)]
  exact h.drift (-q)

theorem mode_step (q : ℝ) (m : ℕ) :
    mode q (m+1) = raise q (mode (q-1) m) := by
  rw [mode,mode,ladder,Nat.cast_succ, show q-((m:ℝ)+1) = q-1-m by ring,
    show q-1-(m:ℝ)+m+1 = q by ring]

theorem mode_lower_step (q : ℝ) (m : ℕ) :
    lower q (mode q (m+1)) = fun y => (q^2-(q-1-m)^2) * mode (q-1) m y := by
  funext y
  rw [mode_step,factor_right q (show ContDiff ℝ ∞ (mode (q-1) m) from ladder_smooth _ _),
    mode_state]
  ring

theorem mode_regular (m : ℕ) (hq : (m:ℝ) < q) : Regular (mode q m) := by
  induction m generalizing q with
  | zero =>
    simpa only [mode,Nat.cast_zero,sub_zero,ladder] using!
      ground_regular (q:=q) (by simpa using hq)
  | succ m ih =>
    have hp : (m:ℝ) < q-1 := by rw [Nat.cast_succ] at hq; linarith
    have hr := ih hp
    have ht : Decays (mode q (m+1)) := by rw [mode_step]; exact hr.raise_decay _
    refine ⟨ht,?_⟩
    have he : deriv (mode q (m+1)) = fun y =>
        (q^2-(q-1-m)^2) * mode (q-1) m y - q * rho y * mode q (m+1) y := by
      funext y
      have hm := congrFun (mode_lower_step q m) y
      exact (eq_sub_iff_add_eq.mpr hm)
    rw [he]
    exact (hr.toDecays.scale _).sub (ht.drift q)

theorem lower_adjoint (q : ℝ) (hf : Regular f) (hg : Regular g) :
    (∫ y, f y * lower q g y) = ∫ y, raise q f y * g y := by
  have hi : (∫ y, f y * deriv g y) = - ∫ y, deriv f y * g y :=
    integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun x _ => (hf.smooth.differentiable (by simp) x).hasDerivAt)
      (fun x _ => (hg.smooth.differentiable (by simp) x).hasDerivAt)
      (hf.toDecays.mul hg.d).integrable (hf.d.mul hg.toDecays).integrable
      (hf.toDecays.mul hg.toDecays).integrable
  simp only [lower, raise, mul_add, add_mul, neg_mul]
  rw [integral_add (hf.toDecays.mul hg.d).integrable
    (hf.toDecays.mul (hg.toDecays.drift q)).integrable,
    integral_add (hf.d.mul hg.toDecays).neg.integrable
    ((hf.toDecays.drift q).mul hg.toDecays).integrable,integral_neg,hi]
  congr 1
  exact integral_congr_ae (Eventually.of_forall (fun x => by ring))

#print axioms Regular.lower_decay
#print axioms Regular.raise_decay
#print axioms ground_pos
#print axioms ground_mono
#print axioms ground_regular
#print axioms mode_step
#print axioms mode_lower_step
#print axioms mode_regular
#print axioms lower_adjoint
end Helmholtz.Instability.P1Strip
