import Helmholtz.P1S5Decay
import Helmholtz.P1S5Shear

/-!
Class C. Lemma 5.9, source/main.tex 3131–3142.
Under θ = arctan(hx), the secant, Fourier character and Jacobian
combine into a rational multiplier whenever the parities match.
-/
noncomputable section
namespace Helmholtz.P1S5Slice
open Real
set_option maxHeartbeats 1350000

def angleWeight (s h : ℝ) (k m : ℕ) (x : ℝ) :=
  let θ := arctan (h*x)
  osc (s*m) θ * ((cos θ:ℂ)⁻¹)^(k+1) * (cos θ:ℂ)^2

variable {s : ℝ}

theorem osc_euler (hs : s = 1 ∨ s = -1) (t : ℝ) :
    osc s t = (cos t:ℂ)+Complex.I*(s:ℂ)*sin t := by
  unfold osc
  rw [show Complex.I*(s:ℂ)*t = ((s*t:ℝ):ℂ)*Complex.I by push_cast; ring,
    Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  rcases hs with rfl|rfl <;> simp [mul_comm]

theorem osc_cancel (s t : ℝ) : osc s t * osc (-s) t = 1 := by
  unfold osc
  rw [← Complex.exp_add]
  push_cast
  ring_nf
  exact Complex.exp_zero

theorem osc_factor (hs : s = 1 ∨ s = -1) (h x : ℝ) :
    osc s (arctan (h*x)) * (cos (arctan (h*x)):ℂ) = factor s h x := by
  have hn : -s = 1 ∨ -s = -1 := by rcases hs with rfl|rfl <;> simp
  have ht : sin (arctan (h*x)) = h*x*cos (arctan (h*x)) := by
    rw [sin_arctan,cos_arctan]
    ring
  have he : (cos (arctan (h*x)):ℂ)*(1-Complex.I*(s:ℂ)*h*x) =
      osc (-s) (arctan (h*x)) := by
    rw [osc_euler hn,ht]
    push_cast
    ring
  unfold factor
  exact eq_inv_of_mul_eq_one_left (by rw [mul_assoc,he,osc_cancel])

theorem osc_pair (hs : s = 1 ∨ s = -1) (h x : ℝ) :
    osc s (arctan (h*x)) ^2 = 2*factor s h x-1 := by
  have hn : -s = 1 ∨ -s = -1 := by rcases hs with rfl|rfl <;> simp
  let t := arctan (h*x)
  have he : osc s t + osc (-s) t = 2*(cos t:ℂ) := by
    rw [osc_euler hs,osc_euler hn]
    push_cast
    ring
  rw [← osc_factor hs]
  change osc s t ^2 = 2*(osc s t*(cos t:ℂ))-1
  linear_combination (osc s t)*he - (osc_cancel s t)

theorem angle_zero (hs : s = 1 ∨ s = -1) (h x : ℝ) :
    angleWeight s h 0 1 x = factor s h x := by
  have hc := Complex.ofReal_ne_zero.mpr (cos_arctan_pos (h*x)).ne'
  rw [← osc_factor hs]
  simp only [angleWeight,Nat.cast_one,mul_one,zero_add,pow_one]
  field_simp

theorem angle_one (s h x : ℝ) : angleWeight s h 1 0 x = 1 := by
  have hc := Complex.ofReal_ne_zero.mpr (cos_arctan_pos (h*x)).ne'
  simp only [angleWeight,osc,Nat.cast_zero,mul_zero,Complex.ofReal_zero,zero_mul,
    Complex.exp_zero,one_mul]
  rw [show (1:ℕ)+1=2 by rfl,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hc)]

theorem angle_freq (hs : s = 1 ∨ s = -1) (h : ℝ) (k m : ℕ) (x : ℝ) :
    angleWeight s h k (m+2) x = (2*factor s h x-1)*angleWeight s h k m x := by
  have he (t : ℝ) : osc (s*((m+2:ℕ):ℝ)) t = osc s t ^2*osc (s*m) t := by
    unfold osc
    rw [pow_two,← Complex.exp_add,← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [angleWeight,he,osc_pair hs,mul_assoc]

theorem angle_order (s h : ℝ) (k m : ℕ) (x : ℝ) :
    angleWeight s h (k+2) m x = (1+((h*x:ℝ):ℂ)^2)*angleWeight s h k m x := by
  have he : ((cos (arctan (h*x)):ℂ)⁻¹)^2 = 1+((h*x:ℝ):ℂ)^2 := by
    rw [inv_pow,← Complex.ofReal_pow,cos_sq_arctan,one_div,Complex.ofReal_inv,inv_inv]
    push_cast
    rfl
  simp only [angleWeight,show k+2+1=k+1+2 by omega,
    pow_add _ (k+1) 2,he]
  ring

#print axioms osc_euler
#print axioms osc_cancel
#print axioms osc_factor
#print axioms osc_pair
#print axioms angle_zero
#print axioms angle_one
#print axioms angle_freq
#print axioms angle_order
end Helmholtz.P1S5Slice
end
