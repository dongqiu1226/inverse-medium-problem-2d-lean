import Helmholtz.P1S5AngularModes

/-!
Class C. Lemma 5.9, source/main.tex 3082–3103.
A jointly continuous spatial derivative on a parameter line gives a
derivative in the uniform norm on the circle. This allows one to
differentiate the sign projections without any uniform Fourier-tail
assumption in the spatial parameter.
-/
noncomputable section
namespace Helmholtz.P1S5Angular
open MeasureTheory AddCircle Real Metric Filter Asymptotics
open scoped Topology
local instance : Fact (0 < 2*π) := ⟨by positivity⟩
set_option maxHeartbeats 1200000

theorem uniform_derivative {f g : ℝ → Wave} (hc : Continuous g)
    (hd : ∀ t θ, HasDerivAt (fun y => f y θ) (g t θ) t) (x : ℝ) :
    HasDerivAt f (g x) x := by
  apply HasDerivAt.of_isLittleO
  apply IsLittleO.of_bound
  intro ε he
  obtain ⟨δ,hδ,hδ'⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x:=x)) ε he
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro θ
  let H := fun z : ℝ => f z θ - (z-x) • g x θ
  have h (z : ℝ) : HasDerivAt H (g z θ - g x θ) z := by
    have hi := ((hasDerivAt_id' z).sub_const x).smul_const (g x θ)
    rw [one_smul] at hi
    exact (hd z θ).sub hi
  have hb (z : ℝ) (hz : z ∈ ball x δ) : ‖deriv H z‖ ≤ ε := by
    rw [(h z).deriv]
    refine ((g z-g x).norm_coe_le_norm θ).trans ?_
    rw [← dist_eq_norm]
    exact (hδ' hz).le
  have hh := (convex_ball x δ).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (h z).differentiableAt) hb (mem_ball_self hδ) hy
  simp only [H,sub_self,zero_smul,sub_zero] at hh
  change ‖f y θ - f x θ - (y-x) • g x θ‖ ≤ _
  rwa [sub_right_comm]

theorem joint_derivative {f g : ℝ → Wave}
    (hc : Continuous (fun p : ℝ × Angle => g p.1 p.2))
    (hd : ∀ t θ, HasDerivAt (fun y => f y θ) (g t θ) t) (x : ℝ) :
    HasDerivAt f (g x) x := by
  have h : Continuous g := (ContinuousMap.curry (⟨_,hc⟩ : C(ℝ × Angle,ℂ))).continuous
  exact uniform_derivative h hd x

#print axioms uniform_derivative
#print axioms joint_derivative
end Helmholtz.P1S5Angular
end
