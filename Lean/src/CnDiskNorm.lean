import CnAbsorbWindow
import CommonDisk

/-!
Lemma 3.2. Identify the integral norm on an open disk with the norm of
the zero extension in the whole-plane L² used for the cut resolvent. No
regularity of the trace on the circle is used for an L² restriction.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison

open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball onBall ball_ae volumeFactor ball_norm)


def diskNorm (r : ℝ) (f : Field) :=
  Real.sqrt (∫ x in ball r, ‖f x‖^2)

theorem disk_nonneg (r : ℝ) (f : Field) : 0 ≤ diskNorm r f := Real.sqrt_nonneg _

theorem factor_nonneg (r : ℝ) : 0 ≤ volumeFactor r := norm_nonneg _

variable {r : ℝ} {f g : Field}

theorem disk_extension (r : ℝ) (hf : Continuous f) :
    diskNorm r f = ‖onBall r f hf‖ := by
  have he : ‖onBall r f hf‖^2 = ∫ x in ball r, ‖f x‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def,← integral_indicator
      (show MeasurableSet (ball r) from measurableSet_ball)]
    apply integral_congr_ae
    filter_upwards [ball_ae r f hf] with x hx
    rw [real_inner_self_eq_norm_sq,hx]
    by_cases h : x ∈ ball r <;> simp [h]
  rw [diskNorm,← he,Real.sqrt_sq (norm_nonneg _)]

theorem disk_sup (hf : Continuous f) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x, ‖x‖ < r → ‖f x‖ ≤ B) : diskNorm r f ≤ B*volumeFactor r := by
  rw [disk_extension _ hf]
  exact ball_norm hf hB (fun x hx ↦ hb x (mem_ball.mp hx))

theorem disk_equal (he : ∀ x, ‖x‖ < r → f x = g x) : diskNorm r f = diskNorm r g := by
  rw [diskNorm,diskNorm]
  congr 1
  apply setIntegral_congr_fun measurableSet_ball
  intro x hx
  dsimp only
  rw [he x (mem_ball.mp hx)]

theorem disk_output (hf : Continuous f) (v : Space)
    (he : ∀ᵐ x : Plane, ‖x‖ ≤ r → v x = f x) : diskNorm r f ≤ ‖v‖ := by
  rw [disk_extension _ hf]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [ball_ae r f hf,he] with x hx hy
  rw [hx]
  by_cases h : x ∈ ball r
  · rw [Set.indicator_of_mem h,hy (mem_ball.mp h).le]
  · rw [Set.indicator_of_notMem h,norm_zero]
    exact norm_nonneg _

theorem disk_add (r : ℝ) (hf : Continuous f) (hg : Continuous g) :
    diskNorm r (f+g) ≤ diskNorm r f+diskNorm r g := by
  have he : onBall r (f+g) (hf.add hg) = onBall r f hf + onBall r g hg := by
    apply Lp.ext
    filter_upwards [ball_ae r (f+g) (hf.add hg),ball_ae r f hf,ball_ae r g hg,
      Lp.coeFn_add (onBall r f hf) (onBall r g hg)] with x hx hy hz hw
    rw [hx,hw,Pi.add_apply,hy,hz]
    by_cases h : x ∈ ball r <;> simp [h]
  rw [disk_extension r (hf.add hg),disk_extension r hf,disk_extension r hg,he]
  exact norm_add_le _ _

theorem disk_load (hf : Continuous f) (hs : ∀ x, 1 < ‖x‖ → f x = 0) :
    ∀ᵐ x : Plane, onBall 2 f hf x = f x := by
  filter_upwards [ball_ae 2 f hf] with x hx
  rw [hx]
  by_cases h : x ∈ ball 2
  · exact Set.indicator_of_mem h f
  · rw [Set.indicator_of_notMem h,hs x (by rw [mem_ball] at h; linarith)]

theorem disk_support (hs : ∀ x, 1 < ‖x‖ → f x = 0) :
    tsupport f ⊆ Metric.closedBall (0:Plane) 1 := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_not_gt (fun h ↦ hx (hs x h))

#print axioms disk_nonneg
#print axioms factor_nonneg
#print axioms disk_extension
#print axioms disk_sup
#print axioms disk_equal
#print axioms disk_output
#print axioms disk_add
#print axioms disk_load
#print axioms disk_support

end Helmholtz.Direct.Comparison
end
