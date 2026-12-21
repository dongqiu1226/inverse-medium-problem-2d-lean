import Helmholtz.P1S6Outer

/-! Section 6.2, class C. Transverse localization for the differential equation and its Fourier rows. -/
noncomputable section
open scoped ContDiff
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

variable {ψ χ : ℝ → ℂ} {w : ℝ × ℝ → ℂ}

def mask (χ : ℝ → ℂ) (w : ℝ × ℝ → ℂ) (z : ℝ × ℝ) := χ z.2 * w z

theorem Patch.masked (hw : Patch w) (hχ : Test χ) : Patch (mask χ w) :=
  hw.weight (hχ.smooth.comp contDiff_snd)

theorem row_mask (ξ : ℝ) (ψ χ : ℝ → ℂ) (w : ℝ × ℝ → ℂ) :
    row ξ ψ (mask χ w) = fun y => χ y * row ξ ψ w y := by
  funext y
  exact slice_scale ξ ψ (fun x => w (x,y)) (χ y)

theorem Patch.mask_dx (hw : Patch w) (hχ : Test χ) : dx (mask χ w) = mask χ (dx w) := by
  funext z
  have h := (((hw.lineX z.2).smooth.differentiable (by simp) z.1).hasDerivAt.const_mul (χ z.2)).deriv
  rw [hw.derivX] at h
  exact (congrFun ((hw.masked hχ).derivX z.2) z.1).symm.trans h

theorem Patch.mask_dy (hw : Patch w) (hχ : Test χ) :
    dy (mask χ w) = fun z => mask (deriv χ) w z + mask χ (dy w) z := by
  funext z
  have h := ((hχ.smooth.differentiable (by simp) z.2).hasDerivAt.mul
    ((hw.lineY z.1).smooth.differentiable (by simp) z.2).hasDerivAt).deriv
  rw [hw.derivY] at h
  exact (congrFun ((hw.masked hχ).derivY z.1) z.2).symm.trans h

theorem Patch.sum_dy (hw : Patch w) {v : ℝ × ℝ → ℂ} (hv : Patch v) :
    dy (fun z => w z + v z) = fun z => dy w z + dy v z := by
  funext z
  rw [dy,fderiv_fun_add (hw.smooth.differentiable (by simp) z)
    (hv.smooth.differentiable (by simp) z)]
  rfl

theorem Patch.mask_helm (hw : Patch w) (hχ : Test χ) (q : ℝ) :
    helm q (mask χ w) = fun z => mask χ (helm q w) z +
      2 * dy (mask (deriv χ) w) z - mask (deriv (deriv χ)) w z := by
  rw [(hw.masked hχ).helm_eq,hw.helm_eq,hw.mask_dx hχ,hw.px.mask_dx hχ,
    hw.mask_dy hχ,(hw.masked hχ.d).sum_dy (hw.py.masked hχ),hw.mask_dy hχ.d,hw.py.mask_dy hχ]
  funext z
  unfold mask
  ring

theorem Patch.mask_row_helm (hw : Patch w) (hχ : Test χ) (hψ : Test ψ) (q ξ : ℝ) :
    row ξ ψ (helm q (mask χ w)) = fun y => row ξ ψ (mask χ (helm q w)) y +
      2 * deriv (row ξ ψ (mask (deriv χ) w)) y - row ξ ψ (mask (deriv (deriv χ)) w) y := by
  rw [hw.mask_helm hχ,(hw.masked hχ.d).row_deriv ξ hψ]
  funext y
  have ha := (((hw.helm_test q).masked hχ).lineX y).smooth.continuous
  have hb := ((hw.masked hχ.d).py.lineX y).smooth.continuous
  have hc := ((hw.masked hχ.d.d).lineX y).smooth.continuous
  unfold row
  have h₂ : Continuous (fun x => 2 * dy (mask (deriv χ) w) (x,y)) := continuous_const.mul hb
  have hadd : Continuous (fun x => mask χ (helm q w) (x,y) + 2 * dy (mask (deriv χ) w) (x,y)) :=
    ha.add h₂
  rw [slice_sub ξ hψ hadd hc,slice_add ξ hψ ha h₂,slice_scale]

#print axioms Patch.masked
#print axioms row_mask
#print axioms Patch.mask_dx
#print axioms Patch.mask_dy
#print axioms Patch.sum_dy
#print axioms Patch.mask_helm
#print axioms Patch.mask_row_helm
end Helmholtz.Instability.P1Strip

