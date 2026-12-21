import Helmholtz.P1S4CFCExp

/-! Lemma 4.4, C. Zeroth- and first-derivative estimates on
a fixed momentum ball. The phase of a unitary wave costs only
one power of its time parameter. -/
noncomputable section
open Set Filter Topology Metric ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Evolution
open scoped Real ContDiff SchwartzMap
namespace Helmholtz.P1S4Amplitudes

structure Bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : Plane → F) (R A : ℝ) : Prop where
  nonneg : 0 ≤ A
  smooth : ContDiff ℝ ∞ u
  size : ∀ x, ‖x‖ ≤ R → ‖u x‖ ≤ A
  derivative : ∀ x, ‖x‖ ≤ R → ‖fderiv ℝ u x‖ ≤ A

variable {f g : Plane → ℂ} {A B R : ℝ}

theorem Bound.mul (hf : Bound f R A) (hg : Bound g R B) :
    Bound (fun x => f x * g x) R (2*A*B) := by
  have ha := hf.nonneg
  have hb := hg.nonneg
  refine ⟨by positivity,hf.smooth.mul hg.smooth,?_,?_⟩
  · intro x hx
    rw [norm_mul]
    exact (mul_le_mul (hf.size _ hx) (hg.size _ hx) (norm_nonneg _) ha).trans
      (by nlinarith)
  intro x hx
  have h₁ := hf.smooth.differentiable (by simp) x
  have h₂ := hg.smooth.differentiable (by simp) x
  change ‖fderiv ℝ (f*g) x‖ ≤ _
  rw [fderiv_mul h₁ h₂]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul]
  refine (add_le_add (mul_le_mul (hf.size _ hx) (hg.derivative _ hx) (norm_nonneg _) ha)
    (mul_le_mul (hg.size _ hx) (hf.derivative _ hx) (norm_nonneg _) hb)).trans_eq ?_
  ring

theorem Bound.constant_mul (hf : Bound f R A) (z : ℂ) :
    Bound (fun x => z*f x) R (‖z‖*A) := by
  have ha := hf.nonneg
  refine ⟨by positivity,contDiff_const.mul hf.smooth,?_,?_⟩
  · intro x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hf.size x hx) (norm_nonneg _)
  intro x hx
  rw [fderiv_const_mul (hf.smooth.differentiable (by simp) x) z,norm_smul]
  exact mul_le_mul_of_nonneg_left (hf.derivative x hx) (norm_nonneg _)

theorem Bound.clock (hf : Bound f R A) (hr : ∀ x, ∃ r : ℝ, f x = (r:ℂ)) (t : ℝ) :
    Bound (fun x => character t (f x)) R ((1+A)*(1+‖t‖)) := by
  have ha := hf.nonneg
  have he (x : Plane) : ‖character t (f x)‖ = 1 := by
    obtain ⟨r,hr⟩ := hr x
    rw [hr,character,mul_right_comm,← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]
  have hb := hf.constant_mul ((t:ℂ)*Complex.I)
  refine ⟨by positivity,hb.smooth.cexp,?_,?_⟩
  · intro x _
    rw [he]
    nlinarith [norm_nonneg t]
  intro x hx
  have hd := ((hb.smooth.differentiable (by simp) x).hasFDerivAt.cexp).fderiv
  unfold character
  rw [hd,norm_smul,show ‖Complex.exp ((t:ℂ)*Complex.I*f x)‖ = 1 from he x,one_mul]
  refine (hb.derivative x hx).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real]
  nlinarith [norm_nonneg t]

#print axioms Bound.mul
#print axioms Bound.constant_mul
#print axioms Bound.clock
end Helmholtz.P1S4Amplitudes
end
