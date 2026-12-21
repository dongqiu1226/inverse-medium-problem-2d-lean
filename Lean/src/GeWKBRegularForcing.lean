import GeWKBRegularChart

/-!
Lemma 5.2, lines 1507–1514. Classification C.
The forcing in the correction is C¹ on each regular polar patch.
Only three derivatives of j enter the calculation.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

open Helmholtz.Concentration.BTwo.Ge (NearC axis)

variable {j : Polar} {r s θ : ℝ}

def Safe (j : Polar) (s θ : ℝ) := ChartC 3 j s θ ∧ 0 < j s θ

theorem Safe.open_patch (h : Safe j s θ) :
    ∀ᶠ p in 𝓝 (s,θ), Safe j p.1 p.2 := by
  have hh : NearC 3 (Function.uncurry j) (s,θ) := h.1
  filter_upwards [hh.around,hh.at_point.continuousAt.tendsto.eventually
    (Ioi_mem_nhds h.2)] with p hp hq
  exact ⟨hp,hq⟩

theorem Safe.force (h : Safe j s θ) : ChartC 1 (forcing j) s θ := by
  have hj := h.1
  have ha := hj.principal_raw h.2
  filter_upwards [h.open_patch,hj.lower (d := 1) (by decide),
    hj.radial.lower (d := 1) (by decide),hj.angular.lower (d := 1) (by decide),
    ha.lower (d := 1) (by decide),ha.radial.lower (d := 1) (by decide),
    ha.angular.lower (d := 1) (by decide),ha.radial.radial,ha.angular.angular]
    with p hs h₀ hx hy h₁ h₂ h₃ h₄ h₅
  have hn : Function.uncurry j p ≠ 0 := hs.2.ne'
  have hL : Function.uncurry (leading j) p ≠ 0 := (leading_pos hs.2).ne'
  have hc : ContDiffAt ℝ 1 (fun _ : ℝ × ℝ ↦ (1:ℝ)) p := contDiffAt_const
  have hd : ContDiffAt ℝ 1 (fun _ : ℝ × ℝ ↦ (2:ℝ)) p := contDiffAt_const
  exact (((h₄.add ((hx.div h₀ hn).mul h₂)).add
    ((hc.div (h₀.pow 2) (pow_ne_zero 2 hn)).mul h₅)).add
    ((hy.div (h₀.pow 3) (pow_ne_zero 3 hn)).neg.mul h₃)).div
      (hd.mul h₁) (mul_ne_zero two_ne_zero hL)

theorem Safe.continuous_slice (h : Safe j s θ) :
    ContinuousAt (fun t ↦ forcing j t θ) s :=
  h.force.at_point.continuousAt.comp (f := fun t : ℝ ↦ (t,θ))
    (show ContinuousAt (fun t : ℝ ↦ (t,θ)) s by fun_prop)

theorem Safe.initial (hrs : r ≤ s) (h : ∀ t ∈ Icc r s, Safe j t θ) :
    InitialForcing j r s θ := by
  have hs := h s ⟨hrs,le_rfl⟩
  refine ⟨?_,?_,hs.continuous_slice⟩
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hrs]
    exact fun t ht ↦ (h t ht).continuous_slice.continuousWithinAt
  · have hh : ContinuousAt (fun t : ℝ ↦ (t,θ)) s := by fun_prop
    have hv : ∀ᶠ t in 𝓝 s, Safe j t θ := hh.tendsto.eventually hs.open_patch
    obtain ⟨u,hu,ho,hmem⟩ := _root_.mem_nhds_iff.mp hv
    have hc : ContinuousOn (fun t ↦ forcing j t θ) u :=
      fun t ht ↦ (Safe.continuous_slice (hu ht)).continuousWithinAt
    exact ⟨u,ho.mem_nhds hmem,hc.aestronglyMeasurable ho.measurableSet⟩

#print axioms Safe.open_patch
#print axioms Safe.force
#print axioms Safe.continuous_slice
#print axioms Safe.initial
end Helmholtz.Paper.WKB
end
