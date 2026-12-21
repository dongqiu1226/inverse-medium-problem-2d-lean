import CnWeakSpace

/-!
Lemma 3.2. A fixed cutoff between radii 4 and 5. All tests produced by
multiplication with it and with its first derivatives have compact support
strictly inside B₆. No derivative of the weak solution is taken pointwise.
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

open Helmholtz.Paper.SmoothRows Helmholtz.Concentration.LocalResolvent


def fourFive : ContDiffBump (0:Plane) := ⟨4,5,by norm_num,by norm_num⟩

def χ : Field := fun x ↦ (fourFive x:ℂ)

theorem χ_smooth : ContDiff ℝ ∞ χ :=
  Complex.ofRealCLM.contDiff.comp fourFive.contDiff

theorem χ_one {x : Plane} (hx : ‖x‖ ≤ 4) : χ x = 1 := by
  have hh : x ∈ Metric.closedBall (0:Plane) fourFive.rIn := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hx
  rw [χ,fourFive.one_of_mem_closedBall hh,Complex.ofReal_one]

theorem χ_zero {x : Plane} (hx : 5 < ‖x‖) : χ x = 0 := by
  have he : fourFive x = 0 := by
    by_contra h
    have hs := subset_tsupport fourFive (show x ∈ Function.support fourFive from h)
    rw [fourFive.tsupport_eq,Metric.mem_closedBall,dist_zero_right] at hs
    exact hx.not_ge hs
  rw [χ,he,Complex.ofReal_zero]

theorem χ_local {x : Plane} (hx : ‖x‖ < 4 ∨ 5 < ‖x‖) :
    ∃ a : ℂ, χ =ᶠ[𝓝 x] fun _ ↦ a := by
  rcases hx with hx|hx
  · refine ⟨1,?_⟩
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
    exact χ_one hy.le
  · refine ⟨0,?_⟩
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    exact χ_zero hy

theorem χ_dx (i : Fin 2) {x : Plane} (hx : ‖x‖ < 4 ∨ 5 < ‖x‖) :
    dx i χ x = 0 := by
  obtain ⟨c,hc⟩ := χ_local hx
  unfold dx
  rw [hc.fderiv_eq]
  simp

theorem χ_second (i : Fin 2) {x : Plane} (hx : ‖x‖ < 4 ∨ 5 < ‖x‖) :
    dx i (dx i χ) x = 0 := by
  have he : dx i χ =ᶠ[𝓝 x] fun _ ↦ (0:ℂ) := by
    rcases hx with hx|hx
    · filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
      exact χ_dx i (.inl hy)
    · filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
      exact χ_dx i (.inr hy)
  rw [dx,he.fderiv_eq]
  simp

theorem χ_lap {x : Plane} (hx : ‖x‖ < 4 ∨ 5 < ‖x‖) : lap χ x = 0 := by
  rw [lap_dx χ_smooth,χ_second _ hx,χ_second _ hx,add_zero]

theorem inside_six {φ : Field} (h : ContDiff ℝ ∞ φ) (hz : ∀ y, 5 < ‖y‖ → φ y = 0) :
    Here 6 φ := by
  have hs : tsupport φ ⊆ Metric.closedBall (0:Plane) 5 := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    exact le_of_not_gt (fun h ↦ hx (hz x h))
  refine ⟨h,(isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs,?_⟩
  exact hs.trans (Metric.closedBall_subset_ball (by norm_num))

theorem cutoff_test {φ : Field} (h : ContDiff ℝ ∞ φ) : Here 6 (χ*φ) :=
  inside_six (χ_smooth.mul h) fun _ hy ↦ by rw [Pi.mul_apply,χ_zero hy,zero_mul]

theorem slope_test {φ : Field} (h : ContDiff ℝ ∞ φ) (i : Fin 2) : Here 6 (dx i χ*φ) :=
  inside_six ((dx_smooth i χ_smooth).mul h) fun _ hy ↦ by
    rw [Pi.mul_apply,χ_dx i (.inr hy),zero_mul]

#print axioms χ_smooth
#print axioms χ_one
#print axioms χ_zero
#print axioms χ_local
#print axioms χ_dx
#print axioms χ_second
#print axioms χ_lap
#print axioms inside_six
#print axioms cutoff_test
#print axioms slope_test

end Helmholtz.Direct.Comparison
end
