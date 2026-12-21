import GeMaskedSignal

/-!
Section 5, lines 1548–1555. Classification C.
The mixed square integral of the directional derivative can be
computed exactly. Its smallest eigenvalue is r^4/12.
-/

noncomputable section
namespace Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real

def sampleCost : ℕ → ℝ
  | 0 => 16
  | n+1 => (2*(2^(n+2))^2+2)*sampleCost n

theorem sampleCost_pos (n : ℕ) : 0 < sampleCost n := by
  induction n with
  | zero => simp [sampleCost]
  | succ n ih => rw [sampleCost]; positivity

theorem mask_energy {w : Phase} {L r a : ℝ} {n : ℕ}
    (hL : 0 ≤ L) (hw : Joint w) (hp : periodic2 w L)
    (hr : 0 ≤ r) (ha : 1 ≤ a) (hs : 2^(n+1)*a*r ≤ L) (x y : ℝ) :
    energy r (masked n w x y a) ≤ sampleCost n * energy L w := by
  induction n generalizing a with
  | zero =>
    have h₂ : 1 ≤ 2*a := by linarith
    have ht : 2*a*r ≤ L := by simpa using hs
    have ht' : a*r ≤ L := by nlinarith
    have h₁ := sample_energy hL hw hp hr h₂ ht x y
    have h₀ := sample_energy hL hw hp hr ha ht' x y
    have h := energy_sub hr (stretch_joint hw x y (2*a)) (stretch_joint hw x y a) 1
    simp only [one_mul,one_pow,mul_one] at h
    rw [sampleCost]
    refine h.trans ?_
    linarith
  | succ n ih =>
    have ht : 2^(n+1)*(2*a)*r ≤ L := by
      rw [← mul_assoc _ 2 a,← pow_succ]
      exact hs
    have hs' : 2^(n+1)*a*r ≤ L := by
      have h₀ : 0 ≤ 2^(n+1)*a*r := by positivity
      linarith
    have hu := ih ha hs'
    have hv := ih (by linarith : 1 ≤ 2*a) ht
    have hm := energy_sub hr (masked_cont hw n x y a) (masked_cont hw n x y (2*a))
      (2^(n+2))
    rw [sampleCost]
    refine hm.trans ((add_le_add (mul_le_mul_of_nonneg_left hu (by positivity))
      (mul_le_mul_of_nonneg_left hv (by positivity))).trans_eq ?_)
    ring

def linearSignal (a b u v : ℝ) := u*a + v*b

theorem linear_cont (a b : ℝ) : Joint (linearSignal a b) :=
  (continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const)

theorem first_moment (r : ℝ) :
    (∫ t in (0:ℝ)..r, t) = r^2/2 := by
  simpa using integral_id (a := (0:ℝ)) (b := r)

theorem second_moment (r : ℝ) :
    (∫ t in (0:ℝ)..r, t^2) = r^3/3 := by
  rw [integral_pow]
  norm_num

theorem inner_energy (u r a b : ℝ) :
    (∫ v in (0:ℝ)..r, (linearSignal a b u v)^2) =
      (a^2*r)*u^2 + (a*b*r^2)*u + b^2*(r^3/3) := by
  have he (v : ℝ) : (linearSignal a b u v)^2 =
      (u*a)^2 + (2*u*a*b)*v + b^2*v^2 := by unfold linearSignal; ring
  simp_rw [he]
  rw [intervalIntegral.integral_add,intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,first_moment,second_moment]
  · ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem linear_energy (r a b : ℝ) :
    energy r (linearSignal a b) =
      r^4*((a^2+b^2)/3 + a*b/2) := by
  unfold energy boxMass
  simp_rw [inner_energy]
  rw [intervalIntegral.integral_add,intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,first_moment,second_moment]
  · ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem linear_lower (r a b : ℝ) :
    r^4*(a^2+b^2) ≤ 12*energy r (linearSignal a b) := by
  rw [linear_energy]
  nlinarith only [show 0 ≤ r^4*(a+b)^2 by positivity]

#print axioms sampleCost_pos
#print axioms mask_energy
#print axioms linear_cont
#print axioms first_moment
#print axioms second_moment
#print axioms inner_energy
#print axioms linear_energy
#print axioms linear_lower
end Helmholtz.Simple.PhaseLift.Single
end
