import CnAngularMass

/-!
Lines 155–158 and 530–545. Extract the actual far pattern with the sign fixed by the Sommerfeld condition. Uniform decay of the remainder is used at fixed incidence only.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison


def outgoingScale (k r : ℝ) := (Real.sqrt r : ℂ) * turn (-(k*r))
def extractTrace (k : ℝ) (v : Field) (r : ℝ) : Slice :=
  fun θ ↦ outgoingScale k r * sectionAt v r θ

variable {k : ℝ} {v : Field} {A : Slice}

theorem axis_smooth : ContDiff ℝ ∞ axis := by
  rw [contDiff_iff_contDiffAt]
  intro t
  apply (contDiffAt_piLp 2).mpr
  intro i
  fin_cases i <;> simp [axis] <;> fun_prop

theorem section_cont (hv : Continuous v) (r : ℝ) : Continuous (sectionAt v r) :=
  hv.comp ((continuous_const (y := r)).smul axis_smooth.continuous)

theorem extract_cont (hv : Continuous v) (k r : ℝ) : Continuous (extractTrace k v r) :=
  continuous_const.mul (section_cont hv r)

theorem scale_norm (k r : ℝ) : ‖outgoingScale k r‖ = Real.sqrt r := by
  simp [outgoingScale,turn,norm_mul,Complex.norm_exp,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]

theorem turn_cancel (x : ℝ) : turn (-x) * turn x = 1 := by
  rw [turn,turn,← Complex.exp_add]
  simp

theorem uniform_trace (ha : Pattern k v A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in atTop, ∀ θ, ‖extractTrace k v r θ - A θ‖ < ε := by
  obtain ⟨e,C,R,hC,hR,h⟩ := ha
  filter_upwards [eventually_ge_atTop R,eventually_gt_atTop (C/ε)] with r hr hr'
  intro θ
  have hp := hR.trans_le hr
  have hq : (Real.sqrt r : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos_of_pos hp).ne'
  have he : outgoingScale k r * (turn (k*r)/(Real.sqrt r:ℂ)) = 1 := by
    rw [outgoingScale,← mul_div_assoc,mul_assoc,turn_cancel,mul_one,div_self hq]
  obtain ⟨hb,hv⟩ := h r hr θ
  rw [extractTrace,sectionAt,hv,← mul_assoc,he,one_mul,add_sub_cancel_left]
  exact hb.trans_lt ((div_lt_iff₀ hp).mpr (by linarith [(div_lt_iff₀ hε).mp hr']))

theorem far_cont (ha : Pattern k v A) (hv : Continuous v) : Continuous A := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨r,hr⟩ := (uniform_trace ha (by positivity : 0 < ε/3)).exists
  have h₁ : Tendsto (extractTrace k v r) (𝓝 x) (𝓝 (extractTrace k v r x)) :=
    (extract_cont hv k r).tendsto x
  filter_upwards [Metric.tendsto_nhds.mp h₁ (ε/3) (by positivity)] with y hy
  have h₂ := dist_triangle (A y) (extractTrace k v r y) (A x)
  have h₃ := dist_triangle (extractTrace k v r y) (extractTrace k v r x) (A x)
  have h₄ : dist (A y) (extractTrace k v r y) < ε/3 := by
    rw [dist_comm,dist_eq_norm]; exact hr y
  have h₅ : dist (extractTrace k v r x) (A x) < ε/3 := by rw [dist_eq_norm]; exact hr x
  linarith

theorem raw_trace_limit (ha : Pattern k v A) (hv : Continuous v) (j : ℤ) :
    Tendsto (fun r ↦ outgoingScale k r * raw (sectionAt v r) j) atTop (𝓝 (raw A j)) := by
  have hA := far_cont ha hv
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/(4*π)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [uniform_trace ha hd] with r hr
  rw [dist_eq_norm,← raw_scale]
  change ‖raw (extractTrace k v r) j-raw A j‖ < ε
  rw [← raw_sub (extract_cont hv _ _) hA]
  have hb : (2*π)*δ < ε := by unfold δ; field_simp; linarith
  exact (raw_le (f := extractTrace k v r - A) (fun θ _ ↦ (hr θ).le) j).trans_lt hb

#print axioms axis_smooth
#print axioms section_cont
#print axioms extract_cont
#print axioms scale_norm
#print axioms turn_cancel
#print axioms uniform_trace
#print axioms far_cont
#print axioms raw_trace_limit

end Helmholtz.Direct.Comparison
end
