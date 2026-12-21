import CnVanishing
import CnCut
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
Proposition 3.3, lines 714–721. Divide an entire function by a root
and apply the maximum principle. The final lemma uses smooth real
tests converted into complex tests for the local Poisson problem.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
open Helmholtz.Direct.Cut Helmholtz.Direct.Interpolation
namespace Helmholtz.WFA2

theorem root_division : RootDivision := by
  intro f hf a ha
  refine ⟨dslope f a, ?_, ?_⟩
  · exact differentiableOn_univ.mp ((Complex.differentiableOn_dslope
      (show (Set.univ : Set ℂ) ∈ 𝓝 a from Filter.univ_mem)).mpr hf.differentiableOn)
  · intro z
    simpa only [smul_eq_mul, ha, sub_zero] using (sub_smul_dslope f a z).symm

theorem disk_maximum : DiskMaximum := by
  intro f hf R hR M hbound
  refine Complex.norm_le_of_forall_mem_frontier_norm_le
    (U := Metric.ball (0 : ℂ) R) Metric.isBounded_ball
    ⟨hf.differentiableOn, hf.continuous.continuousOn⟩ ?_
    (subset_closure (Metric.mem_ball_self hR))
  intro z hz
  rw [frontier_ball _ hR.ne', Metric.mem_sphere, dist_zero_right] at hz
  exact hbound z hz

theorem distribution_unique :
    ∀ r : ℝ, 0 < r → ∀ v : Space,
      (∀ φ : Plane → ℂ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
        tsupport φ ⊆ Metric.ball 0 r → (∫ x, v x * φ x) = 0) →
      ∀ᵐ x : Plane, ‖x‖ < r → v x = 0 := by
  intro r _ v h
  have hi : LocallyIntegrable (fun x ↦ v x) volume :=
    (Lp.memLp v).locallyIntegrable (by norm_num)
  have hu : ∀ᵐ x : Plane, x ∈ Metric.ball 0 r → v x = 0 := by
    refine Metric.isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hi.locallyIntegrableOn (Metric.ball 0 r)) ?_
    intro g hg hc hs
    have ha : tsupport (fun x ↦ (g x : ℂ)) ⊆ tsupport g :=
      tsupport_comp_subset (g := Complex.ofReal) (by simp) g
    have hz := h (Complex.ofReal ∘ g)
      ⟨Complex.ofRealCLM.contDiff.comp hg, hc.comp_left (by simp), ha.trans hs⟩
    simpa only [Function.comp_apply, Complex.real_smul, mul_comm] using hz
  simpa only [Metric.mem_ball, dist_zero_right] using hu

#print axioms root_division
#print axioms disk_maximum
#print axioms distribution_unique
end Helmholtz.WFA2
