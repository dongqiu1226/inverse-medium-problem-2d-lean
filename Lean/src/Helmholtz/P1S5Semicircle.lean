import Helmholtz.P1S5TraceSigns
import Helmholtz.P1S5Shear

/-!
Class C. Lemma 5.9, source/main.tex 3131–3142.
A half-turn changes the character by its parity. Thus it suffices
to integrate on a single semicircle for the matching modes.
-/
noncomputable section
namespace Helmholtz.P1S5Slice
open Helmholtz.P1S5Angular MeasureTheory Real AddCircle
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1400000

variable {s : ℝ} {n k : ℕ} {f : ℝ → ℂ} {l : ℤ}

theorem osc_turn (hs : s = 1 ∨ s = -1) (n : ℕ) (t : ℝ) :
    osc (s*n) (t+π) = (-1:ℂ)^n * osc (s*n) t := by
  have he : Complex.exp (Complex.I*(s:ℂ)*π) = -1 := by
    rcases hs with rfl|rfl
    · rw [Complex.ofReal_one,mul_one,mul_comm,Complex.exp_pi_mul_I]
    rw [Complex.ofReal_neg,Complex.ofReal_one,mul_neg_one,neg_mul,mul_comm,
      Complex.exp_neg_pi_mul_I]
  unfold osc
  rw [← he,← Complex.exp_nat_mul,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem shifted_integral (hg : Continuous f) (a : ℝ) (b : ℂ)
    (ht : ∀ t, f (t+π) = b*f t) :
    (∫ t in a..a+2*π, f t) = (1+b)*(∫ t in a..a+π, f t) := by
  have he : (∫ t in a+π..a+2*π, f t) = b*(∫ t in a..a+π, f t) := by
    rw [show a+2*π=a+π+π by ring,← intervalIntegral.integral_comp_add_right]
    simp_rw [ht,intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable a (a+π)) (hg.intervalIntegrable _ _),he,add_mul,one_mul]

theorem whole_period (hf : Continuous f) (hs : s = 1 ∨ s = -1)
    (ht : ∀ t, f (t+π) = (-1:ℂ)^(k+1)*f t)
    (hz : (k+1)%2=n%2 → (∫ t in -(π/2)..π/2, osc (s*n) t*f t) = 0) :
    (∫ t in -(π/2)..-(π/2)+2*π, osc (s*n) t*f t) = 0 := by
  let g := fun t => osc (s*n) t*f t
  have hg : Continuous g := by unfold g osc; fun_prop
  have he (t : ℝ) : g (t+π) = (-1:ℂ)^(n+(k+1))*g t := by
    unfold g
    rw [osc_turn hs,ht,pow_add]
    ring
  rw [shifted_integral hg _ _ he,show -(π/2)+π=π/2 by ring]
  by_cases hp : (k+1)%2=n%2
  · exact mul_eq_zero_of_right _ (hz hp)
  have hodd : _root_.Odd (n+(k+1)) := ⟨(n+(k+1))/2,by omega⟩
  rw [hodd.neg_one_pow,add_neg_cancel,zero_mul]

theorem character (hl : -(l:ℝ) = s*n) (x : ℝ) :
    fourier (-l) (x : Helmholtz.P1S5Angular.Angle) = osc (s*n) x := by
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  rw [fourier_coe_apply,← hl,osc]
  congr 1
  push_cast
  field_simp

theorem coeff_zero (hf : Continuous f) (hp : Function.Periodic f (2*π))
    (hs : s = 1 ∨ s = -1) (hl : -(l:ℝ) = s*n)
    (ht : ∀ t, f (t+π) = (-1:ℂ)^(k+1)*f t)
    (hz : (k+1)%2=n%2 → (∫ t in -(π/2)..π/2, osc (s*n) t*f t) = 0) :
    coeff f l = 0 := by
  have he := whole_period hf hs ht hz
  obtain ⟨w,rfl⟩ := descend hp hf
  rw [show coeff (asReal w) = fourierCoeff w from unroll w,
    fourierCoeff_eq_intervalIntegral w l (-(π/2))]
  simp_rw [character hl,smul_eq_mul]
  exact smul_eq_zero_of_right _ he

#print axioms osc_turn
#print axioms shifted_integral
#print axioms whole_period
#print axioms character
#print axioms coeff_zero
end Helmholtz.P1S5Slice
end
