import NextA3Product
import NextA2Sample
import ScDoubleFourier
import Helmholtz.P1S4PhasePartition

/-! Real smooth symbols, in the actual action convention. The compact
output of a left quantization maps L² to L¹ for every positive scale.
The composition formula uses no derivative of the fields being tested. -/
noncomputable section
namespace Helmholtz.StaticConstruction.Kernels
open MeasureTheory Set Filter ContinuousLinearMap FourierTransform
open Helmholtz.Data (Plane)
open Helmholtz.Interfaces (Pair)
open Helmholtz.Nontrapping (Signal)
open Helmholtz.Nontrapping.LongChain (Op)
open Helmholtz.Nontrapping.ShellGain
open Helmholtz.Nontrapping.EscapeGraph (inverseIntegral posPhase scaled)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (character_negative cutoff_l1)
open Helmholtz.P1S4Test (action Limited)
open scoped ComplexConjugate InnerProduct SchwartzMap ContDiff Real

variable {h C R S : ℝ} {a b : Pair → ℝ} {E : Envelope h C}

def slice (a : Pair → ℝ) (x ξ : Plane) : ℂ := a (x,ξ)
def profile (a : Pair → ℝ) (h : ℝ) := Arc.quantize (slice a) h

theorem smooth_slice (ha : Limited R a) (x : Plane) :
    ContDiff ℝ ∞ (slice a x) ∧ HasCompactSupport (slice a x) := by
  refine ⟨Complex.ofRealCLM.contDiff.comp (ha.smooth.comp (contDiff_const.prodMk contDiff_id)),?_⟩
  apply HasCompactSupport.intro (isCompact_closedBall (0:Plane) R)
  intro ξ hξ
  simp only [Metric.mem_closedBall,dist_zero_right,not_le] at hξ
  have hz : R < ‖(x,ξ)‖ := by rw [Prod.norm_def]; exact hξ.trans_le (le_max_right _ _)
  rw [slice,ha.vanish _ hz,Complex.ofReal_zero]

theorem reads (ha : Limited R a) (hh : 0 < h) : Reads (action h a) (profile a h) := by
  intro f hf
  filter_upwards [ha.eval hh f] with x hx
  obtain ⟨hs,hk⟩ := smooth_slice ha x
  have hi : Integrable (fun ξ => slice a x (scaled h ξ)) :=
    (hs.continuous.integrable_of_hasCompactSupport hk).comp_smul
      (show 2*π*h ≠ 0 by positivity)
  obtain ⟨h₁,h₂⟩ := P1S4Mode.physical x hi f hf
  exact ⟨h₁,hx.2.trans h₂⟩

theorem output_l1 (ha : Limited R a) (hh : 0 < h) (v : Signal) :
    Integrable (action h a v : Plane → ℂ) := by
  apply cutoff_l1 (isCompact_closedBall (0:Plane) R) (action h a v)
  filter_upwards [ha.eval hh v] with x hx hnot
  simp only [Metric.mem_closedBall,dist_zero_right,not_le] at hnot
  have hz (ξ : Plane) : a (x,ξ) = 0 :=
    ha.vanish _ (by rw [Prod.norm_def]; exact hnot.trans_le (le_max_left _ _))
  rw [hx.2]
  simp [P1S4Test.integrand,hz]

theorem symmetry (a : Pair → ℝ) (h : ℝ) (x y : Plane) :
    conj (profile a h y (y-x)) = profile a h y (x-y) := by
  unfold profile Arc.quantize Arc.physical inverseIntegral
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [map_mul,← character_negative,neg_sub,slice,Complex.conj_ofReal]

theorem frozen (ha : Limited R a) (hb : Limited S b) (hh : 0 < h) :
    Frozen (profile a h) (profile b h) (profile (a*b) h) := by
  intro x
  obtain ⟨h₁,h₁'⟩ := smooth_slice ha x
  obtain ⟨h₂,h₂'⟩ := smooth_slice hb x
  obtain ⟨h₃,h₃'⟩ := smooth_slice (ha.mul hb.smooth) x
  obtain ⟨f,hf,hf'⟩ := Arc.realization hh h₁ h₁'
  obtain ⟨g,hg,hg'⟩ := Arc.realization hh h₂ h₂'
  obtain ⟨k,hk,hk'⟩ := Arc.realization hh h₃ h₃'
  refine ⟨f,g,k,hf,hg,hk,?_⟩
  intro ξ
  rw [hf',hg',hk',slice,slice,slice,Pi.mul_apply,Complex.ofReal_mul]

theorem main_term (ha : Limited R a) (hb : Limited S b) (hh : 0 < h) (hc : 1 ≤ C)
    (hA : Controlled E (profile a h)) (hB : Controlled E (profile b h)) :
    ‖adjoint (action h a) * (action h b) - action h (a*b)‖ ≤ (C^2+3*C^3)*h := by
  have hc' := zero_lt_one.trans_le hc
  have hu := hA.skew hh hc' (reads ha hh) (symmetry a h)
  have hv := hB.opNorm hc' (reads hb hh)
  have hw := multiply hh hc hA hB (frozen ha hb hh) (reads ha hh) (reads hb hh)
    (reads (ha.mul hb.smooth) hh) (output_l1 hb hh)
  have he : adjoint (action h a) * action h b - action h (a*b) =
      (adjoint (action h a) - action h a) * action h b +
        (action h a * action h b - action h (a*b)) := by rw [sub_mul]; abel
  rw [he]
  refine ((norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
    (mul_le_mul hu hv (norm_nonneg _) (by positivity))) hw)).trans_eq ?_
  ring

end Helmholtz.StaticConstruction.Kernels
end
