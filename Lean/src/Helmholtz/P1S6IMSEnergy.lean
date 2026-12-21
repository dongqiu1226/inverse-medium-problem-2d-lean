import Helmholtz.P1S6IMSScalar
import Helmholtz.P1S6EnergyData

/-! Lemma 6.2, lines 2310–2332. Class C. Only the compact momentum ball of radius two needs Fourier control. The uncontrolled part is absorbed by the Green identity. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model Filter
open scoped Real
namespace Cone


open TestSpace Real
variable (M : Model ℂ) {h b : ℝ} {u g : Waves area} {D : Set ℂ} {φ : C(ℂ,ℝ)}

def errorSize (φ : C(ℂ,ℝ)) (hs : ContDiff ℝ ∞ φ) (u : Waves area) :=
  ‖spatial (derivCut φ hs 1) u‖ + ‖spatial (derivCut φ hs Complex.I) u‖

def freqBall := Metric.closedBall (0:ℂ) 2

theorem cutoff_energy (bg : M.Background) (ht : 0 < h)
    (he : Weak insertTest (freeDifferential h) (baseOp area coordinates M) u g)
    (hr : InteriorRegularity) (hg : GreenTesting) (hp : GradientPlancherel)
    (hd : IsOpen D) (hc : closure D ⊆ Metric.ball (0:ℂ) 4)
    (hz : ∀ᵐ z ∂area, coordinates z ∈ D → g z = 0)
    (hs : ContDiff ℝ ∞ φ) (hf : tsupport φ ⊆ D)
    (hb : 0 ≤ b) (hfreq : ∀ ξ ∈ freqBall, ‖sample φ h ξ u‖ ≤ b) :
    h * ‖spatial φ u‖ ≤ 2 * (√(volume.real freqBall) * b) + h^2 * errorSize φ hs u := by
  obtain ⟨a,c,ha,hc'⟩ := hr M h ht u g he D hd hc
  have hG := hg M h ht u g he D hd hc a c ha hc' φ hs hf
  rw [spatial_zero hf hz,add_zero] at hG
  have hU := hG.le.trans (index_bound M bg _)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hp h ht D hd hc u a c ha hc' φ hs hf
  have hi (z : Waves area) (e : ℂ) :
      ‖gradTerm φ hs u z e‖^2 = energyTerm φ hs u z e + ‖spatial (derivCut φ hs e) u‖^2 :=
    ims (spatial_self φ) _ _
  have hm : h^2 * (‖gradTerm φ hs u a 1‖^2 + ‖gradTerm φ hs u c Complex.I‖^2) ≤
      ‖spatial φ u‖^2 + h^2 * (errorSize φ hs u)^2 := by
    rw [hi,hi,errorSize]
    linarith [show 0 ≤ h^2 * ‖spatial (derivCut φ hs 1) u‖ *
      ‖spatial (derivCut φ hs Complex.I) u‖ by positivity]
  have hK : IsCompact freqBall := isCompact_closedBall _ _
  have hh := split_fourier (b:=b) h₁ h₂ hK.measurableSet hK.measure_lt_top.ne
    (fun ξ => sq_nonneg _) (fun ξ hξ => by
      rw [freqBall,Metric.mem_closedBall,dist_zero_right] at hξ
      exact le_of_not_ge hξ)
    (fun ξ hξ => pow_le_pow_left₀ (norm_nonneg _) (hfreq ξ hξ) 2)
  rw [h₃,h₄] at hh
  apply ims_absorb ht (by linarith [Real.pi_gt_three] : 1 ≤ 2*π) (norm_nonneg _)
    (by positivity) (by unfold errorSize; positivity)
  rw [mul_pow (√(volume.real freqBall)),Real.sq_sqrt (by positivity : 0 ≤ volume.real freqBall),← mul_assoc (4:ℝ) (volume.real freqBall)]
  exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (sq_nonneg _)))


#print axioms errorSize
#print axioms freqBall
#print axioms cutoff_energy
end Cone
end Helmholtz.Instability.P1HS

