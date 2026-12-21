import CoRowFubini

/-! Paper 1049, 1072. Distinct rows, with the normalization of dσ. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ComplexConjugate ContDiff
namespace Helmholtz.Paper.SmoothRows
open Helmholtz.Radial.Circle Helmholtz.Direct.Cut
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (timeKernel)

theorem localized_density_ab {h : ℝ} {κ S : Kernel} {A B : Mask} {x y : Plane} {w : RowFamily}
    (hi : Integrable (rightRow h κ A.2 w x))
    (hj : Integrable (rightRow h κ B.2 w y))
    (hS : ∀ y z, gram (w y) (w z) = ((4*Real.pi*h^2:ℝ):ℂ)*S y z) :
    gram (applyMask h κ A w x) (applyMask h κ B w y) =
      ((4*Real.pi*h^2:ℝ):ℂ)*sidesAB h κ A B x y S := by
  let d : ℂ := (2*Real.pi:ℝ)
  let c : ℂ := (4*Real.pi*h^2:ℝ)
  have hd : d ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity : (2*Real.pi:ℝ) ≠ 0)
  have he (y z : Plane) : inner ℂ (w y) (w z) = (d*c)*S y z := by
    have h₁ : inner ℂ (w y) (w z) / d = c*S y z := hS y z
    rw [(div_eq_iff hd).mp h₁]
    ring
  unfold gram
  rw [apply_second hj]
  simp_rw [apply_first hi,he,leftTest_mul,rightTest_mul]
  change d * c * sidesAB h κ A B x y S / d = c * sidesAB h κ A B x y S
  field_simp

#print axioms localized_density_ab
end Helmholtz.Paper.SmoothRows
end
