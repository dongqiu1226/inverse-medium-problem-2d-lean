import CnArrivalSlope

/-!
Lemma 2.1 and Appendix A. Reconstruct a positive smooth metric from logarithmic convolution, preserving physical support with the selected outer collar.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Moser

open Trace Coarse Evolution Frenet


def rebuild (f : Fn) : Fn := fun x ↦ Real.exp (2*f x)
def valueCost (C : ℝ) := 2*(Real.exp 2*C)
def logJetCost (C : ℝ) := valueCost C*(1+C^2)+Real.exp 2*C

variable {n m f w : Fn} {C R ρ A r : ℝ}

theorem rebuild_log (f : Fn) : logWeight (rebuild f) = f := by
  funext p
  rw [logWeight,rebuild,Real.log_exp]
  ring

theorem rebuild_smooth (hf : test f) : ContDiff ℝ ∞ (rebuild f) :=
  (contDiff_const.mul hf.1).exp

theorem rebuild_force (hf : test f) : force (rebuild f) = impulse f := by
  rw [force_log ((rebuild_smooth hf).differentiable (by simp))
    (fun x ↦ Real.exp_pos _),rebuild_log]

theorem rebuild_support (hw : Bump w) (hm : flatOutside m R)
    (hr : 1 ≤ r) (hR : R + 1/2 ≤ ρ) :
    flatOutside (rebuild (smooth w (logWeight m) (step r))) ρ := by
  intro x hx
  have h₀ : smooth w (logWeight m) (step r) x = 0 := by
    have he : (fun z ↦ w z * logWeight m (x-step r • z)) = (fun _ ↦ (0:ℝ)) := by
      funext z
      rcases le_or_gt ‖z‖ 1 with hs | hs
      · have h₁ := (displaced hs x (Trace.rate r)).trans (step_le hr)
        have h₂ := dist_triangle x (x-step r • z) 0
        rw [dist_zero_right,dist_zero_right,dist_comm,dist_eq_norm] at h₂
        have h₃ : R < ‖x-step r • z‖ := by unfold step at *; linarith
        simp [logWeight,hm _ h₃]
      · simp [hw.support z hs]
    rw [smooth,he]
    simp
  simp [rebuild,h₀]

theorem exp_segment {a b H : ℝ} (ha : Real.exp a ≤ H) (hb : Real.exp b ≤ H) :
    |Real.exp a-Real.exp b| ≤ H*|a-b| := by
  have he (x y : ℝ) (hx : Real.exp x ≤ H) : Real.exp x-Real.exp y ≤ H*|x-y| := by
    have h₀ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
    rw [← Real.exp_add,show x+(y-x) = y by ring] at h₀
    calc
      _ ≤ Real.exp x * (x-y) := by linarith
      _ ≤ Real.exp x * |x-y| := mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have h₁ := he b a hb
  rw [abs_sub_comm] at h₁
  exact abs_le.mpr ⟨by linarith,he a b ha⟩

theorem rebuild_value (hm : Bounds m C) (hμ : Mollified m A r f)
    (hε : A * Trace.rate r ≤ 1) (x : Plane) :
    rebuild f x ≤ Real.exp 2*C ∧
      |rebuild f x - m x| ≤ valueCost C*(A*Trace.rate r) := by
  have hp := hm.pos x
  have hv := hμ.value x
  unfold logWeight at hv
  have hd : |2*f x-Real.log (m x)| ≤ 2*(A*Trace.rate r) := by
    rw [show 2*f x-Real.log (m x) = 2*(f x-Real.log (m x)/2) by ring,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left hv (by norm_num)
  have hu : Real.exp (2*f x) ≤ Real.exp 2*C := by
    calc
      _ ≤ Real.exp (2+Real.log (m x)) := Real.exp_le_exp.mpr (by
        linarith [(le_abs_self _).trans hd])
      _ ≤ _ := by
        rw [Real.exp_add,Real.exp_log hp]
        exact mul_le_mul_of_nonneg_left (hm.upper x) (Real.exp_pos _).le
  refine ⟨hu,?_⟩
  have h₁ : Real.exp (Real.log (m x)) ≤ Real.exp 2*C := by
    rw [Real.exp_log hp]
    exact (hm.upper _).trans (le_mul_of_one_le_left hm.cp.le
      (by linarith [Real.add_one_le_exp 2]))
  have hh := exp_segment hu h₁
  rw [Real.exp_log hp] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left hd ((Real.exp_pos _).trans_le hu).le).trans_eq
    (by unfold valueCost; ring))

#print axioms rebuild_log
#print axioms rebuild_smooth
#print axioms rebuild_force
#print axioms rebuild_support
#print axioms exp_segment
#print axioms rebuild_value

end Helmholtz.Concentration.Shortening.Rounding.Moser
end
