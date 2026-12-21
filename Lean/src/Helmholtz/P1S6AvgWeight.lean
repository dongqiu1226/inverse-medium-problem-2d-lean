import Mathlib.Analysis.Calculus.MeanValue
import Helmholtz.P1S6Avg

/-! Lemma 6.3, lines 2513–2555. Class C. The two weights needed for the cut kernel obey a quadratic translation inequality. A first-order gain uses only three finite absolute moments. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Cutoff
open MeasureTheory Filter
open scoped Topology

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {μ : Measure E}

structure Good (w : E × E → ℝ) : Prop where
  range : ∀ x, 0 ≤ w x ∧ w x ≤ 1
  translate : ∀ x z, w (x-z) ≤ 2*(1+‖z‖^2)*w x

def mass (φ : E → ℝ) (T : ℝ) (y : E) := ‖φ y‖ * (2*(1+(T*‖y‖)^2)) * ‖y‖

structure Density (μ : Measure E) (φ : E → ℝ) : Prop where
  integrable : Integrable φ μ
  unit : (∫ y, φ y ∂μ) = 1
  moment : ∀ T : ℝ, Integrable (mass φ T) μ

variable {w : E × E → ℝ} {φ : E → ℝ} {t T : ℝ}

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [NormedSpace ℝ E] in
theorem unit_weight : Good (fun _ : E × E => (1:ℝ)) where
  range := fun _ => ⟨zero_le_one,le_rfl⟩
  translate := fun _ z => by nlinarith [sq_nonneg ‖z‖]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [NormedSpace ℝ E] in
theorem decay_weight : Good (fun x : E × E => (1+‖x.2‖^2)⁻¹) where
  range x := ⟨by positivity,inv_le_one_of_one_le₀ (by nlinarith)⟩
  translate x z := by
    rw [Prod.snd_sub,← div_eq_mul_inv,le_div_iff₀ (by positivity),
      inv_mul_le_iff₀ (by positivity)]
    have h := norm_add_le (x.2-z.2) z.2
    rw [sub_add_cancel] at h
    have hl := h.trans (add_le_add_right (norm_snd_le z) _)
    have hh := pow_le_pow_left₀ (norm_nonneg _) hl 2
    nlinarith [sq_nonneg (‖x.2-z.2‖-‖z‖),mul_nonneg (sq_nonneg ‖x.2-z.2‖) (sq_nonneg ‖z‖)]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem gain_local (hw : Good w) {g : E × E → F} (hg : Differentiable ℝ g)
    {D : ℝ} (hd : 0 ≤ D) (h : ∀ x, ‖fderiv ℝ g x‖ ≤ D*w x)
    (ht : 0 < t) (ht' : t ≤ T) (x : E × E) (y : E) :
    ‖g x - g (x-shift t y)‖ ≤ D*(2*(1+(T*‖y‖)^2)*w x)*(t*‖y‖) := by
  let r := t*‖y‖
  have hr : 0 ≤ r := mul_nonneg ht.le (norm_nonneg _)
  have he : ‖shift t y‖ = t*‖y‖ := by
    rw [shift,Prod.norm_def,norm_zero,norm_smul,Real.norm_of_nonneg ht.le,max_eq_right hr]
  have hb (u : E × E) (hu : u ∈ Metric.closedBall x r) :
      ‖fderiv ℝ g u‖ ≤ D*(2*(1+(T*‖y‖)^2)*w x) := by
    have hl : ‖x-u‖ ≤ T*‖y‖ := by
      rw [← dist_eq_norm,dist_comm]
      exact (Metric.mem_closedBall.mp hu).trans (mul_le_mul_of_nonneg_right ht' (norm_nonneg _))
    have ha := hw.translate x (x-u)
    rw [sub_sub_cancel] at ha
    refine (h u).trans (mul_le_mul_of_nonneg_left (ha.trans ?_) hd)
    exact mul_le_mul_of_nonneg_right (by gcongr) (hw.range x).1
  have hm : x-shift t y ∈ Metric.closedBall x r := by
    rw [Metric.mem_closedBall,dist_comm,dist_eq_norm,sub_sub_cancel,he]
  have hh := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hg z) hb hm (Metric.mem_closedBall_self hr)
  rwa [sub_sub_cancel,he] at hh


#print axioms Good
#print axioms mass
#print axioms Density
#print axioms unit_weight
#print axioms decay_weight
#print axioms gain_local
end Cutoff
end Helmholtz.Instability.P1Flow

