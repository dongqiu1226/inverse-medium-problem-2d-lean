import Helmholtz.P1S6States
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv

/-! Section 6, lines 2390–2423, C. Verify the full strip Helmholtz
equation for the guided modes, including the original physical scale. -/
noncomputable section
open scoped ContDiff Real
namespace Helmholtz.Instability.P1Strip

def second (f : ℝ → ℂ) := deriv (deriv f)

theorem beam_x (q : ℝ) (m : ℕ) (y x : ℝ) :
    HasDerivAt (fun z => beam q m z y)
      (beam q m x y * ((q-m:ℝ):ℂ) * Complex.I) x := by
  have h := ((((hasDerivAt_id' x).const_mul (q-m:ℝ)).ofReal_comp.mul_const
    Complex.I).cexp).mul_const (mode q m y:ℂ)
  convert h using 1 <;> try rfl
  unfold beam
  push_cast
  ring

theorem beam_xx (q : ℝ) (m : ℕ) (x y : ℝ) :
    second (fun z => beam q m z y) x = -((q-m:ℝ):ℂ)^2 * beam q m x y := by
  have h : deriv (fun z => beam q m z y) =
      fun z => beam q m z y * ((q-m:ℝ):ℂ) * Complex.I :=
    funext fun z => (beam_x q m y z).deriv
  rw [second,h,(((beam_x q m y x).mul_const ((q-m:ℝ):ℂ)).mul_const Complex.I).deriv]
  linear_combination ((q-m:ℝ):ℂ)^2 * beam q m x y * Complex.I_sq

theorem beam_y (q : ℝ) (m : ℕ) (x y : ℝ) :
    HasDerivAt (beam q m x)
      (Complex.exp ((((q-m)*x:ℝ):ℂ)*Complex.I) * Complex.ofReal (deriv (mode q m) y)) y :=
  ((ladder_smooth (q-m) m).differentiable (by simp) y).hasDerivAt.ofReal_comp.const_mul _

theorem beam_yy (q : ℝ) (m : ℕ) (x y : ℝ) :
    second (beam q m x) y =
      (-((q:ℂ)*(q+1)*index y) + ((q-m:ℝ):ℂ)^2) * beam q m x y := by
  have he : deriv (beam q m x) = fun z =>
      Complex.exp ((((q-m)*x:ℝ):ℂ)*Complex.I) * Complex.ofReal (deriv (mode q m) z) :=
    funext fun z => (beam_y q m x z).deriv
  have hd : Differentiable ℝ (deriv (mode q m)) :=
    (derivative_smooth (ladder_smooth (q-m) m)).differentiable (by simp)
  have h := mode_state q m y
  rw [transverse] at h
  have h₂ : deriv (deriv (mode q m)) y = (-q*(q+1)*index y+(q-m:ℝ)^2)*mode q m y := by
    linarith
  rw [second,he,((hd y).hasDerivAt.ofReal_comp.const_mul _).deriv,h₂,beam]
  push_cast
  ring

theorem beam_pde (q : ℝ) (m : ℕ) (x y : ℝ) :
    second (fun z => beam q m z y) x + second (beam q m x) y +
      (q:ℂ)*(q+1)*index y*beam q m x y = 0 := by
  rw [beam_xx,beam_yy]
  ring

def order (k lam : ℝ) := Real.sqrt ((k/lam)^2+1/4) - 1/2

theorem order_identity (k lam : ℝ) (hl : lam ≠ 0) :
    lam^2*order k lam*(order k lam+1) = k^2 := by
  have h := Real.sq_sqrt (show 0 ≤ (k/lam)^2+1/4 by positivity)
  unfold order
  rw [show (Real.sqrt ((k/lam)^2+1/4)-1/2+1) =
      (Real.sqrt ((k/lam)^2+1/4)+1/2) by ring,mul_assoc,mul_comm (_-_),← sq_sub_sq, h]
  field_simp
  ring

def guided (k lam : ℝ) (m : ℕ) (x y : ℝ) := beam (order k lam) m (lam*x) (lam*y)

theorem guided_half (k lam : ℝ) (hl : lam ≠ 0) (m : ℕ) (x y : ℝ) :
    guided k lam m (x+π/lam) (-y) =
      (-Complex.I * Complex.exp ((Real.sqrt ((k/lam)^2+1/4):ℂ)*π*Complex.I)) *
      guided k lam m x y := by
  rw [guided,guided,mul_add,mul_div_cancel₀ _ hl,mul_neg,beam_half,order,sub_add_cancel]

theorem scale_second {f : ℝ → ℂ} (hf : Differentiable ℝ f)
    (hd : Differentiable ℝ (deriv f)) (lam x : ℝ) :
    second (fun z => f (lam*z)) x = (lam:ℂ)^2 * second f (lam*x) := by
  have h₁ (z : ℝ) := (hf (lam*z)).hasDerivAt.scomp z ((hasDerivAt_id' z).const_mul lam)
  have h₂ : deriv (fun z => f (lam*z)) = fun z => lam • deriv f (lam*z) := by
    funext z
    simpa only [mul_one] using! (h₁ z).deriv
  have h₃ := (hd (lam*x)).hasDerivAt.scomp x ((hasDerivAt_id' x).const_mul lam)
  rw [second,h₂]
  have hh : HasDerivAt (fun z => lam • deriv f (lam*z)) (lam • (lam • second f (lam*x))) x := by
    simpa only [mul_one] using! h₃.const_smul lam
  rw [hh.deriv,Complex.real_smul,Complex.real_smul]
  ring

theorem guided_pde (k lam : ℝ) (hl : lam ≠ 0) (m : ℕ) (x y : ℝ) :
    second (fun z => guided k lam m z y) x + second (guided k lam m x) y +
      (k:ℂ)^2 * index (lam*y) * guided k lam m x y = 0 := by
  let q := order k lam
  have h₁ : Differentiable ℝ (fun z => beam q m z (lam*y)) :=
    fun z => (beam_x q m _ z).differentiableAt
  have h₂ : Differentiable ℝ (deriv (fun z => beam q m z (lam*y))) := by
    rw [show deriv (fun z => beam q m z (lam*y)) =
        (fun z => beam q m z (lam*y)*((q-m:ℝ):ℂ)*Complex.I) from
        funext fun z => (beam_x q m _ z).deriv]
    exact (h₁.mul_const _).mul_const _
  have h₃ : Differentiable ℝ (beam q m (lam*x)) :=
    fun z => (beam_y q m _ z).differentiableAt
  have h₄ : Differentiable ℝ (deriv (beam q m (lam*x))) := by
    rw [show deriv (beam q m (lam*x)) = fun z =>
        Complex.exp ((((q-m)*(lam*x):ℝ):ℂ)*Complex.I) * Complex.ofReal (deriv (mode q m) z)
        from funext fun z => (beam_y q m _ z).deriv]
    exact (Complex.ofRealCLM.differentiable.comp
      ((derivative_smooth (ladder_smooth (q-m) m)).differentiable (by simp))).const_mul _
  change second (fun z => beam q m (lam*z) (lam*y)) x +
    second (fun z => beam q m (lam*x) (lam*z)) y +
    (k:ℂ)^2 * index (lam*y) * beam q m (lam*x) (lam*y) = 0
  have he : (lam:ℂ)^2*(q:ℂ)*(q+1) = (k:ℂ)^2 := by exact_mod_cast order_identity k lam hl
  rw [scale_second h₁ h₂,scale_second h₃ h₄,← he]
  linear_combination (lam:ℂ)^2 * beam_pde q m (lam*x) (lam*y)

#print axioms scale_second
#print axioms guided_pde
#print axioms beam_x
#print axioms beam_xx
#print axioms beam_y
#print axioms beam_yy
#print axioms beam_pde
#print axioms order_identity
#print axioms guided_half
end Helmholtz.Instability.P1Strip
