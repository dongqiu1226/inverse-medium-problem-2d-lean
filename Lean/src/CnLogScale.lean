import CnBumpMean
import CnUnitArc

/-!
Appendix A. Choose ε=exp(−4r²), so the first derivative error is O(exp(−r²)) and the graph L² cost is O(r). All frame and direction choices come after the constants.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff ComplexConjugate
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Trace

def rate (r : ℝ) := Real.exp (-(r^2))
def step (r : ℝ) := (rate r)^4

theorem rate_pos (r : ℝ) : 0 < rate r := Real.exp_pos _
theorem step_pos (r : ℝ) : 0 < step r := pow_pos (rate_pos r) _

theorem rate_small {r : ℝ} (hr : 1 ≤ r) : rate r ≤ 1/2 := by
  rw [rate,Real.exp_neg]
  rw [← one_div,div_le_iff₀ (Real.exp_pos _)]
  nlinarith [Real.add_one_le_exp (r^2)]

theorem step_le {r : ℝ} (hr : 1 ≤ r) : step r ≤ 1/2 := by
  apply (pow_le_pow_left₀ (rate_pos r).le (rate_small hr) 4).trans
  norm_num

theorem step_log (r : ℝ) : -Real.log (step r) = 4*r^2 := by
  rw [step,Real.log_pow,rate,Real.log_exp]
  norm_num

structure Mollified (m : Fn) (A r : ℝ) (f : Fn) : Prop where
  regular : test f
  value : ∀ p, |f p-logWeight m p| ≤ A*rate r
  derivative : ∀ p, ‖impulse f p - force m p‖ ≤ A*rate r
  graph : Supported (size f) (A*r^2)

def Admits (m : Fn) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ r : ℝ, 1 ≤ r → ∃ f : Fn, Mollified m A r f

theorem by_mollifying (hi : Inversion) (hP : Plancherel) (hS : PartialSchwartz)
    (hd : Differentiation) (hc : Convolution) (hD : SmoothDerivative)
    (hE : Embedding) (hC : Composition) {ρ m : Fn} {R M : ℝ}
    (hρ : Bump ρ) (hm : Continuous m) (hp : ∀ p, 0 < m p)
    (hf : flatOutside m R) (h₅ : Hfive (contrast m) M) :
    ContDiff ℝ 1 m ∧ ∃ A : ℝ, 0 < A ∧ ∀ r : ℝ, 1 ≤ r →
      Mollified m A r (smooth ρ (logWeight m) (step r)) := by
  obtain ⟨hcm,hw,N,L,hN,hL,hq⟩ := sobolev_log hE hC hm hp hf h₅
  have hs := compact_log hf
  obtain ⟨B,hB,hu⟩ := size_supported hi hP hS hd hc hw.continuous hs hρ hN
  refine ⟨hcm,4*L+4*B,by positivity,?_⟩
  intro r hr
  have hε := step_pos r
  have ht := rate_pos r
  refine ⟨(hc _ _ hw.continuous hs hρ.smooth _ hε).1,?_,?_,?_⟩
  · intro p
    exact (approx_value hρ hw.continuous hq hL ht p).trans
      (mul_le_mul_of_nonneg_right (by linarith) ht.le)
  · intro p
    rw [force_log (hcm.differentiable one_ne_zero) hp]
    exact (approx_impulse hD hρ hw hs hq hL ht p).trans
      (mul_le_mul_of_nonneg_right (by linarith) ht.le)
  · have hh := hu _ hε (step_le hr)
    rw [step_log] at hh
    refine hh.mono (fun _ ↦ le_rfl) ?_
    nlinarith only [mul_nonneg hL.le (sq_nonneg r)]

theorem admits_of_sobolev (hi : Inversion) (hP : Plancherel) (hS : PartialSchwartz)
    (hd : Differentiation) (hc : Convolution) (hD : SmoothDerivative)
    (hE : Embedding) (hC : Composition) {ρ m : Fn} {R M : ℝ}
    (hρ : Bump ρ) (hm : Continuous m) (hp : ∀ p, 0 < m p)
    (hf : flatOutside m R) (h₅ : Hfive (contrast m) M) :
    ContDiff ℝ 1 m ∧ Admits m := by
  obtain ⟨h,A,hA,hu⟩ := by_mollifying hi hP hS hd hc hD hE hC hρ hm hp hf h₅
  exact ⟨h,A,hA,fun r hr ↦ ⟨_,hu r hr⟩⟩

#print axioms rate_pos
#print axioms step_pos
#print axioms rate_small
#print axioms step_le
#print axioms step_log
#print axioms by_mollifying
#print axioms admits_of_sobolev

end Helmholtz.Concentration.Shortening.Rounding.Trace
end
