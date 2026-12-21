import Helmholtz.P1S6Modal

/-! Section 6. The commutator of a compact horizontal cutoff with the actual strip equation. -/
noncomputable section
open scoped ContDiff
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

variable {ψ : ℝ → ℂ} {w : ℝ × ℝ → ℂ}

theorem Patch.row_helm (hw : Patch w) (q ξ : ℝ) (hψ : Test ψ) (y : ℝ) :
    op q ξ (row ξ ψ w) y = -row ξ ψ (helm q w) y -
      2*Complex.I*ξ*row ξ (deriv ψ) w y + row ξ (deriv (deriv ψ)) w y := by
  have hf := (hw.lineX y).smooth
  have hx := (hw.px.px.lineX y).smooth
  have hy := (hw.py.py.lineX y).smooth
  have he := slice_second ξ hψ hf
  rw [hw.derivX,hw.px.derivX] at he
  rw [op,hw.row_deriv ξ hψ, hw.py.row_deriv ξ hψ,hw.helm_eq]
  unfold row
  rw [slice_add ξ hψ (f:=fun x => dx (dx w) (x,y) + dy (dy w) (x,y))
    (g:=fun x => ((q*(q+1)*index y:ℝ):ℂ) * w (x,y)) (hx.continuous.add hy.continuous)
    (continuous_const.mul hf.continuous),
    slice_add ξ hψ hx.continuous hy.continuous, he,slice_scale]
  push_cast
  ring

theorem Patch.row_tail (hw : Patch w) {q ξ : ℝ} {m : ℕ} (hψ : Test ψ)
    (hm : (m:ℝ) ≤ q) (hξ : q-m ≤ |ξ|) :
    (ξ^2-(q-m)^2)^2 * tail q m (row ξ ψ w) ≤
      mass (fun y => -row ξ ψ (helm q w) y - 2*Complex.I*ξ*row ξ (deriv ψ) w y +
        row ξ (deriv (deriv ψ)) w y) := by
  rw [← funext (hw.row_helm q ξ hψ)]
  exact (hw.row_test ξ hψ).tail_bound hm hξ

#print axioms Patch.row_helm
#print axioms Patch.row_tail
end Helmholtz.Instability.P1Strip
