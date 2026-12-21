import Helmholtz.OpticalComparison

/-!
Class C. Lemma 5.5, source/main.tex 1678–1682.
Concavity of the optical speed and the unperturbed minimizing
competitor give a supporting line to the true boundary distance.
It touches from above for both signs of the perturbation.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
set_option maxHeartbeats 1400000
open Helmholtz.Simple.OpticalComparison (speed length travel gap Minimizing Allowed)
open Helmholtz.Simple
variable {b t : ℝ} {a d : Medium} {f : Plane → ℝ} {γ η : OpticalComparison.Rays}

theorem speed_support (hd : ∀ x, d.n x = a.n x + t * f x) (x : Plane) :
    speed d x ≤ speed a x + (t/2)*(f x / speed a x) := by
  have hp : 0 < speed a x := Real.sqrt_pos.mpr (a.pos x)
  rw [← mul_div_assoc,← sub_le_iff_le_add',le_div_iff₀ hp]
  have ha : speed a x ^ 2 = a.n x := Real.sq_sqrt (a.pos x).le
  have h₁ : speed d x ^ 2 = d.n x := Real.sq_sqrt (d.pos x).le
  nlinarith only [sq_nonneg (speed d x-speed a x),ha,h₁,hd x]

theorem length_support (hd : ∀ x, d.n x = a.n x + t * f x)
    (hf : Continuous f) {c : ℝ → Plane} (hc : ContDiff ℝ 1 c) :
    length (speed d) c ≤ length (speed a) c + (t/2) * length (fun x => f x / speed a x) c := by
  have hi (g : Plane → ℝ) (hg : Continuous g) : IntervalIntegrable
      (fun u => g (c u) * ‖deriv c u‖) volume 0 1 :=
    ((hg.comp hc.continuous).mul (contDiff_one_iff_deriv.mp hc).2.norm).intervalIntegrable _ _
  have hq := hf.div a.cont.sqrt (fun x => (Real.sqrt_pos.mpr (a.pos x)).ne')
  have hI := hi (fun x => f x / speed a x) hq
  have hj := (hi (speed a) a.cont.sqrt).add (hI.const_mul (t/2))
  unfold length
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add
    (hi (speed a) a.cont.sqrt) (hI.const_mul (t/2))]
  apply intervalIntegral.integral_mono_on zero_le_one (hi (speed d) d.cont.sqrt) hj
  intro u _
  simpa only [add_mul,mul_assoc] using
    mul_le_mul_of_nonneg_right (speed_support hd (c u)) (norm_nonneg (deriv c u))

theorem gap_support (ha : Minimizing b a γ) (hm : Minimizing b d η)
    (hd : ∀ x, d.n x = a.n x + t * f x) (hf : Continuous f) (s r : ℝ) :
    gap d a η γ s r ≤ (t/2) * length (fun x => f x / speed a x) (γ s r) := by
  rw [gap,sub_le_iff_le_add',travel,travel]
  exact ((hm s r).2 _ (ha s r).1).trans (length_support hd hf (ha s r).1.1)

theorem support_value {w : ℝ → ℝ} {C : ℝ} (hw : DifferentiableAt ℝ w 0)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), t * w t ≤ (t/2)*C) : w 0 = (2:ℝ)⁻¹ * C := by
  have he : IsLocalMax (fun t => t * w t - t * ((2:ℝ)⁻¹*C)) 0 := by
    filter_upwards [h] with t ht
    change t * w t - t * ((2:ℝ)⁻¹*C) ≤ 0 * w 0 - 0 * ((2:ℝ)⁻¹*C)
    linarith
  have hh := he.hasDerivAt_eq_zero
    (((hasDerivAt_id' (0:ℝ)).mul hw.hasDerivAt).sub
      ((hasDerivAt_id' (0:ℝ)).mul_const ((2:ℝ)⁻¹*C)))
  simpa [sub_eq_zero] using hh

#print axioms speed_support
#print axioms length_support
#print axioms gap_support
#print axioms support_value
end Helmholtz.Interfaces.RayForms
end
