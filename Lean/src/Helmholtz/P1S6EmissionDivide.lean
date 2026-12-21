import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Helmholtz.P1S6EmissionJets
import Helmholtz.P1S6EmissionGeometry

/-! Lemma 6.3, lines 2513–2555. Class C. A single smooth compact reciprocal works for every admissible x, z and ξ. No implicit uniformity in a nonstationary phase theorem is required. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Emission
open Model Filter
open scoped Topology

open ContinuousLinearMap

variable [FiniteDimensional ℝ E]

def cap4 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : ContDiffBump (0:E) :=
  ⟨4,5,by norm_num,by norm_num⟩

def joint (p : E × E × E × E) :=
  cap4 (E × E × E × E) p * divide (-inner ℝ p.2.1 p.2.2.2 + fderiv ℝ travel (p.1-p.2.2.1) p.2.1)

theorem joint_smooth : ContDiff ℝ ∞ (joint (E:=E)) := by
  have h₁ : ContDiff ℝ ∞ (fun p : E × E × E × E => p.2.1) := by fun_prop
  have h₂ : ContDiff ℝ ∞ (fun p : E × E × E × E => p.2.2.2) := by fun_prop
  have h₃ : ContDiff ℝ ∞ (fun p : E × E × E × E => p.1-p.2.2.1) := by fun_prop
  exact (cap4 (E × E × E × E)).contDiff.mul (divide_smooth.comp (((h₁.inner ℝ h₂).neg).add
    (((travel_smooth.fderiv_right (m:=∞) le_rfl).comp h₃).clm_apply h₁)))

set_option maxHeartbeats 420000 in
theorem joint_uniform (x z ξ : ℕ → E) :
    Uniform (fun i y => joint (y,x i,z i,ξ i)) := by
  have hc : HasCompactSupport (joint (E:=E)) := by
    refine (cap4 (E × E × E × E)).hasCompactSupport.mono ?_
    intro p hp he
    exact hp (mul_eq_zero_of_left he _)
  have ht := translate (fixed joint_smooth hc) (fun i => (0,x i,z i,ξ i))
  have hk := BoundedJets.pullback ht (inl ℝ E (E × E × E)) (by exact norm_inl_le_one _ _ _)
  simpa only [Function.comp_def,inl_apply,Prod.mk_add_mk,add_zero,zero_add] using hk

theorem joint_inverse {x y z ξ : E} (hm : Zone (mid x y) ξ) (hy : ‖x-y‖ ≤ 1/32)
    (hz : ‖z‖ ≤ 1) : joint (y,x,z,ξ) * fderiv ℝ (phase x z ξ) y x = 1 := by
  have hp := slope hm hy hz
  obtain ⟨hx,hv,_⟩ := separated hm hy hz
  have ha : cap4 (E × E × E × E) (y,x,z,ξ) = 1 := by
    apply ContDiffBump.one_of_mem_closedBall
    simp only [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,cap4,max_le_iff]
    exact ⟨hv,hx,by linarith,by linarith [hm.2.2.2]⟩
  change (cap4 (E × E × E × E) (y,x,z,ξ) * divide (-inner ℝ x ξ + fderiv ℝ travel (y-z) x)) * _ = 1
  rw [ha,one_mul,← phase_df,divide_far (hp.trans (le_abs_self _)),inv_mul_cancel₀ (by linarith)]

#print axioms joint_smooth
#print axioms joint_uniform
#print axioms joint_inverse
end Emission
end Helmholtz.Instability.P1Flow

