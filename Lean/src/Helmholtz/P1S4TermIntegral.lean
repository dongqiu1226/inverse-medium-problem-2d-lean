import Helmholtz.P1S4TermContinuous
import Helmholtz.P1S4TermSupport
import Helmholtz.P1S4BoundedSignal

/-! Lemma 4.7, C. The parameter integral exists for the genuine
three-leg kernels and bounded measurable weights. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open Helmholtz.Nontrapping Helmholtz.P1Path Helmholtz.P1S4Reference
namespace Helmholtz.P1S4Actual

variable {Z B : Set Phase} {Φ : Flow} {T R l d r : ℝ}
variable {α : Type} [MeasurableSpace α]

theorem PhysicalBox.term_integral (K : PhysicalBox Z B Φ T R l d r) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ q v, Test q → Test v →
    ∀ (μ : Measure α) [IsFiniteMeasure μ] (t : α → Times) (a : α → ℂ),
    Measurable t → Measurable a → ∀ C : ℝ, 0 ≤ C →
    (∀ x z, ‖K.term h x (t z) (a z) q v‖ ≤ C) →
    (∀ x, Integrable (fun z => K.term h x (t z) (a z) q v) μ) ∧
    ∃ f : Signal, ⇑f =ᵐ[volume] (fun x => ∫ z, K.term h x (t z) (a z) q v ∂μ) ∧
    ‖f‖ ≤ Real.sqrt (volume.real (closedBall (0:Plane) (R+d))) * μ.real univ * C := by
  filter_upwards [K.term_cont,self_mem_nhdsWithin] with h hg hh q v hq hv μ _ t a ht ha C hc hb
  refine signal_integral μ (isCompact_closedBall _ _)
    (fun x z => K.term h x (t z) (a z) q v) ?_
    (fun x hx z => K.term_zero hh hx _ _ _ _) hc hb
  have H := (ha.comp (measurable_snd (α := Plane))).mul
    ((hg q v hq hv).measurable.comp (measurable_fst.prodMk (ht.comp measurable_snd)))
  simp only [Function.comp_def,term,one_mul] at H
  exact H

#print axioms PhysicalBox.term_integral
end Helmholtz.P1S4Actual
end
