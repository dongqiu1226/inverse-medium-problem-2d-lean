import P1S5RawControl

/-!
Class C. Lemma 5.5, source/main.tex 1629–1633.
State the physical measurement for arbitrary measurable representatives.
Both the time integral and the angular L² integral are finite.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff ENNReal
set_option maxHeartbeats 1400000
def raySize (b : ℝ) (n : Medium) (f : Plane → ℝ) :=
  Real.sqrt (∫ q, rayIntegral n (actualFlow b) (actualExit b) f q ^ 2 ∂incomingMeasure b)

theorem actual_size {S : Set Medium} {b : ℝ} {n : Medium} {v : Contrast} {f : Plane → ℝ}
    (h : RayInput S b (actualFlow b) (actualExit b) (actualTransform b))
    (hn : n ∈ S) (hv : Supported v) (hf : Measurable f) (he : f =ᵐ[volume] (v : Plane → ℝ)) :
    (∀ᵐ q ∂incomingMeasure b, IntegrableOn
      (fun t => f (actualFlow b n q t).1 / n.n (actualFlow b n q t).1) (Icc 0 (actualExit b n q))) ∧
    MemLp (rayIntegral n (actualFlow b) (actualExit b) f) 2 (incomingMeasure b) ∧
    raySize b n f = ‖actualTransform b n v‖ := by
  have hi := h.2.2.1 n hn v hv f hf he
  have hj : ⇑(actualTransform b n v) =ᵐ[incomingMeasure b]
      rayIntegral n (actualFlow b) (actualExit b) f :=
    hi.mono fun _ hq => hq.2
  refine ⟨hi.mono fun _ hq => hq.1,(Lp.memLp _).ae_eq hj,?_⟩
  have hs : (∫ q, rayIntegral n (actualFlow b) (actualExit b) f q ^ 2 ∂incomingMeasure b) =
      ‖actualTransform b n v‖^2 := by
    rw [←real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hj] with q hq
    rw [Real.inner_apply,hq,pow_two]
  rw [raySize,hs,Real.sqrt_sq (norm_nonneg _)]

#print axioms actual_size
end Helmholtz.Interfaces.RayForms
end
