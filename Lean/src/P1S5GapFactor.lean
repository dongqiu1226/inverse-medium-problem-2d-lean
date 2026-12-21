import P1S5GapAverage

/-!
Class C. Lemma 5.5, source/main.tex 1678–1682.
An unscaled C² gap vanishing at the base point has a jointly C¹
secant. The construction uses only the fundamental theorem of calculus.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
set_option maxHeartbeats 1400000
variable {b T : ℝ} {n : Medium} {u : Rays} {τ : ExitTimes}
  {f g : Plane → ℝ} {v : Contrast} {E : EndpointChange b} {F : ArcPair × ℝ → ℝ}

def parameterSlope (F : ArcPair × ℝ → ℝ) (p : (ArcPair × ℝ) × ℝ) :=
  fderiv ℝ F (p.1.1,p.2*p.1.2) (0,1)

theorem parameter_regular (h : ContDiff ℝ 2 F) :
    ContDiff ℝ 1 (parameterSlope F) := by
  have hi : ContDiff ℝ 1 (fun p : (ArcPair × ℝ) × ℝ => (p.1.1,p.2*p.1.2)) := by
    fun_prop
  exact ((h.fderiv_right (m:=1) (by norm_num)).comp hi).clm_apply contDiff_const

theorem parameter_deriv (h : ContDiff ℝ 2 F) (z : ArcPair) (t s : ℝ) :
    HasDerivAt (fun r => F (z,r*t)) (t * parameterSlope F ((z,t),s)) s := by
  have hj : HasDerivAt (fun r => (z,r*t)) ((0,t) : ArcPair × ℝ) s := by
    simpa using (hasDerivAt_const s z).prodMk ((hasDerivAt_id' s).mul_const t)
  have hd := (h.differentiable (by norm_num) (z,s*t)).hasFDerivAt.comp_hasDerivAt s
    (f:=fun r => (z,r*t)) hj
  rw [show ((0,t) : ArcPair × ℝ) = t • ((0,1) : ArcPair × ℝ) from by simp,
    map_smul,smul_eq_mul] at hd
  exact hd

theorem gap_factor (h : ContDiff ℝ 2 F) (hz : ∀ z, F (z,0) = 0) :
    ∃ G : ArcPair × ℝ → ℝ, ContDiff ℝ 1 G ∧ ∀ z t, F (z,t) = t * G (z,t) := by
  have hs := parameter_regular h
  refine ⟨partialAv 1 (parameterSlope F),partial_regular hs 1,?_⟩
  intro z t
  have hc : Continuous (fun s => t * parameterSlope F ((z,t),s)) :=
    continuous_const.mul (hs.continuous.comp (continuous_const.prodMk continuous_id))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun r => F (z,r*t)) (f':=fun r => t * parameterSlope F ((z,t),r))
    (fun s _ => parameter_deriv h z t s) (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one,←integral_Icc_eq_integral_Ioc,
    integral_const_mul,one_mul,zero_mul,hz,sub_zero] at he
  exact he.symm

#print axioms parameter_regular
#print axioms parameter_deriv
#print axioms gap_factor
end Helmholtz.Interfaces.RayForms
end
