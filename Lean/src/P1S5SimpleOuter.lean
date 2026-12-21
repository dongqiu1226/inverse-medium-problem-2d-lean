import P1S5PhysicalRay
import P1S5Concentration

/-!
Class C. Lemma 5.9, source/main.tex 2084–2094, 3005–3231.
The simple endpoint input used in Appendix B.2 also yields the
outer minimizing rays. The family is constant in the parameter for
the latter application. No global existence result for complete
metrics is needed.
-/
noncomputable section
namespace Helmholtz.Concentration.P1S5Geometry
open Helmholtz.Simple.OpticalVariation Set Metric Filter MeasureTheory
open Helmholtz.P1S5Flow
open scoped Topology NNReal ENNReal ContDiff
set_option maxHeartbeats 1400000

open Helmholtz.Concentration.BTwo.Ge
variable {B R e δ β : ℝ} {l : ℕ} {n : Medium} {u : Helmholtz.Data.Medium}
  {z w : Plane}

open Helmholtz.Concentration.Lines.Endpoint (circlePoint_norm)
open Helmholtz.Data (arcPair)
open Helmholtz.Simple (PaperConcentration)

theorem outer_of_simple (hS : SimpleEndpoint) (hb : 1 ≤ B) (hl : 3 ≤ l) (β : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ smallClass l β δ, OuterRays B u.n := by
  obtain ⟨d,hd,H⟩ := hS
  have hB : 0 < B := by linarith
  have hR : 1 ≤ 3*B := by linarith
  let δ := min (1/2) (d/(3*B)^2)
  have hδ : δ ≤ 1/2 := min_le_left _ _
  have hk : δ*(3*B)^2 ≤ d := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨δ,by unfold δ; positivity,?_⟩
  intro u hu q _
  obtain ⟨hn,hf⟩ := small_close hu (by omega)
  let z := outerPoint B q.1
  let w := outerPoint B q.2
  have hz : ‖z‖ = B := circlePoint_norm hB _
  have hw : ‖w‖ = B := circlePoint_norm hB _
  by_cases h : z = w
  · obtain ⟨r,h₀,h₁,hq⟩ := constant_segment u.n hz
    obtain ⟨g,hg,hg'⟩ := minimal_extension hn hδ hf hb r h₀ h₁ hq
    exact ⟨g,hg,hg'.trans h⟩
  have hne : (3*B)⁻¹ • z ≠ (3*B)⁻¹ • w := by
    intro he
    apply h
    simpa only [smul_inv_smul₀ (show 3*B ≠ 0 by positivity)] using congrArg ((3*B) • ·) he
  obtain ⟨hc,ha⟩ := pull_small hu hl hR hk
  obtain ⟨x,p,g,hr⟩ := H 2 le_rfl (pullMetric (3*B) u.n) hc ha (fun _ _ _ _ => u.pos _)
    _ (scale_disk hb hz.le) _ (scale_disk hb hw.le) hne
  obtain ⟨r,h₀,h₁,hq⟩ := physical_segment hn hδ hb hz hw hr hc
  exact minimal_extension hn hδ hf hb r h₀ h₁ hq

theorem angle_concentration (hS : SimpleEndpoint)
    (hb : 1 ≤ B) (hm : 5 ≤ (l:ℝ)+β) (hβ : 0 < β) (hv : β ≤ 1) (he : 0 < e) :
    PaperConcentration arcPair (smallClass l β e) twoSize (observed B) ((l:ℝ)+β) := by
  have hl : 3 ≤ l := by exact_mod_cast (by linarith : (3:ℝ) ≤ l)
  exact concentration_from_rays hS hb hm hβ hv he (outer_of_simple hS hb hl β)

#print axioms outer_of_simple
#print axioms angle_concentration
end Helmholtz.Concentration.P1S5Geometry
end
