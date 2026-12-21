import P1S5CylinderBounds
import P1S5SpeedSupport

/-!
Class C. Lemma 5.5, source/main.tex 1678–1684.
A smooth gap secant is only a regularity input. Its value at zero
and the factor one half follow from the minimizing competitor.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
set_option maxHeartbeats 1400000
variable {b T : ℝ} {n : Medium} {u : Rays} {τ : ExitTimes}
  {f g : Plane → ℝ} {v : Contrast} {E : EndpointChange b} {F : ArcPair × ℝ → ℝ}
variable {H : Cylinder}
open Helmholtz.Simple
open Helmholtz.Simple.OpticalComparison (speed length travel gap Minimizing Joint Incoming FlatDiagonal tangent)
variable {a d : Medium} {γ η : OpticalComparison.Rays} {t : ℝ}

theorem secant_zero (h : ContDiff ℝ 1 F) (ha : Minimizing b a γ) (hf : Continuous f)
    (hs : ∀ᶠ t in 𝓝 (0:ℝ), ∃ (d : Medium) (η : OpticalComparison.Rays),
      (∀ x, d.n x = a.n x + t * f x) ∧ Minimizing b d η ∧
      ∀ s r, gap d a η γ s r = t * F ((s,r),t)) (z : ArcPair) :
    F (z,0) = (2:ℝ)⁻¹ * length (fun x => f x / speed a x) (γ z.1 z.2) := by
  refine support_value (w:=fun t => F (z,t)) ?_ ?_
  · exact ((h.differentiable (by norm_num) (z,0)).hasFDerivAt.comp (0:ℝ)
      (hasFDerivAt_prodMk_right z 0)).differentiableAt
  filter_upwards [hs] with t ht
  obtain ⟨d,η,hd,hm,he⟩ := ht
  rw [← he]
  exact gap_support ha hm hd hf z.1 z.2

theorem arc_slice (h : ContDiff ℝ 1 F) (z : ArcPair) (t : ℝ) :
    ds (fun y => F (y,t)) z = dArc F (z,t) := by
  have hd := (h.differentiable (by norm_num) (z,t)).hasFDerivAt.comp z
    (f:=fun y => (y,t)) (hasFDerivAt_prodMk_left z t)
  change fderiv ℝ (F ∘ fun y => (y,t)) z _ = _
  rw [hd.fderiv]
  rfl

theorem secant_slope (h : ContDiff ℝ 1 F)
    (he : ∀ s r, gap d a η γ s r = t * F ((s,r),t)) (z : ArcPair) :
    deriv (fun s => gap d a η γ s z.2) z.1 = t * dArc F (z,t) := by
  have hj : HasDerivAt (fun s : ℝ => ((s,z.2),t)) (((1,0):ArcPair),0) z.1 :=
    ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2)).prodMk (hasDerivAt_const z.1 t)
  have hh := (h.differentiable (by norm_num) (z,t)).hasFDerivAt.comp_hasDerivAt z.1
    (f:=fun s => ((s,z.2),t)) hj
  simp only [he]
  exact (hh.const_mul t).deriv

theorem secant_second (h : ContDiff ℝ 1 F)
    (he : ∀ s r, gap d a η γ s r = t * F ((s,r),t)) :
    Continuous (Function.uncurry (tangent (gap d a η γ))) := by
  have hd : Continuous (fun z : ArcPair => t * fderiv ℝ F (z,t) (((0,1) : ArcPair),0)) :=
    continuous_const.mul (((h.continuous_fderiv (by norm_num)).comp
      (continuous_id.prodMk continuous_const)).clm_apply continuous_const)
  refine hd.congr (fun z => ?_)
  have hj : HasDerivAt (fun r : ℝ => ((z.1,r),t)) (((0,1):ArcPair),0) z.2 :=
    ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2)).prodMk (hasDerivAt_const z.2 t)
  have hh := (h.differentiable (by norm_num) (z,t)).hasFDerivAt.comp_hasDerivAt z.2
    (f:=fun r => ((z.1,r),t)) hj
  have he' : gap d a η γ z.1 = fun r => t * F ((z.1,r),t) := funext (he z.1)
  change _ = deriv (gap d a η γ z.1) z.2
  rw [he']
  exact (hh.const_mul t).deriv.symm

#print axioms secant_zero
#print axioms arc_slice
#print axioms secant_slope
#print axioms secant_second
end Helmholtz.Interfaces.RayForms
end
