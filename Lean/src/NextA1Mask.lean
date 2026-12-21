import NextA1Inputs
import NextA1ShortPair

/-!
The incoming trace is replaced only on the physical disk. The original
spectral window supplies the off-band estimate. After multiplication by
the spatial plateau the two assertions give a global window bound for
the very same trimmed field that occurs in the short and long pieces.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Early

open Set MeasureTheory Filter
open scoped Topology Real InnerProduct
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap (trim)
open Helmholtz.Nontrapping.ShellGain.Causal
open Helmholtz.Paper.SmoothRows (weighted gram)
open Helmholtz.P1S4Actual (Pure)
open Helmholtz.ShortSymbol (Symbol)

variable {a b h X Z : ℝ} {χ ω : ℝ → ℝ} {m : ℝ → Plane → ℝ} {B L : Symbol}
    {l : Plane → ℝ} {R U s : ResolvingRows}

theorem masked_density (h : ℝ) (l u : Plane → ℝ) (χ : ℝ → ℝ)
    (R s : ResolvingRows) (κ : SpatialKernel) (E : ℝ) (x y : Plane) :
    (χ E:ℂ)*densityPair h (R E x) (maskRow h κ (planeMask l) u s E y) =
      (l y:ℂ)*factor h χ R s u E x y := by
  have he : maskRow h κ (planeMask l) u s E y = (l y:ℂ) • arrivals h u s E y := by
    rw [plane_mask_row,arrivals,weighted,mul_smul,Complex.coe_smul]
    rfl
  rw [he,factor,densityPair,densityPair,gram,gram,inner_smul_right]
  ring

theorem masked_time (hl : plateau l (3/2) 2) (hL : Pure L) (hh : 0 < h)
    (m : ℝ → Plane → ℝ) (B : Symbol) (χ ω : ℝ → ℝ) (E : ℝ) (x y : Plane) :
    timeKernel h ω (fieldKernel m B (trim l L) χ h) E x y =
      (l y:ℂ)*timeKernel h ω (fieldKernel m B L χ h) E x y := by
  rw [timeKernel,timeKernel,mul_left_comm (l y:ℂ),← integral_const_mul (l y:ℂ)]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  rw [Late.trim_field hl.1 hL hh]
  ring

theorem mask_bound (hl : plateau l (3/2) 2) (y : Plane) (v : ℂ) :
    ‖(l y:ℂ)*v‖ ≤ ‖v‖ := by
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hl.2.1 y).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hl.2.1 y).2

theorem masked_window (hh : 0 < h) (hx : 0 ≤ X) (hz : 0 ≤ Z)
    (hl : plateau l (3/2) 2) (hL : Pure L)
    (hd : DiskDensity a b h X χ ω univ R s (m h) (fieldKernel m B L χ h))
    (hw : windowLoss a b h 7 Z χ ω R U (fieldKernel m B L χ h)) (κ : SpatialKernel) :
    windowLoss a b h 7 (X+Z) χ ω R (maskRow h κ (planeMask l) (m h) s)
      (fieldKernel m B (trim l L) χ h) := by
  constructor
  · intro E hE x y
    rw [masked_density,masked_time hl hL hh,← mul_sub]
    by_cases hy : ‖y‖ ≤ 2
    · refine (mask_bound hl _ _).trans ((hd E hE x (mem_univ _) y hy).trans ?_)
      rw [show (7:ℝ)+1=(8:ℕ) by norm_num,Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hz) (by positivity)
    rw [hl.2.2.2.2 y (le_of_not_ge hy),Complex.ofReal_zero,zero_mul,norm_zero]
    positivity
  intro E hE x y
  rw [masked_time hl hL hh]
  exact (mask_bound hl _ _).trans ((widen_loss hw (le_add_of_nonneg_left hx) hh).2 E hE x y)

end Helmholtz.Nontrapping.ShellGain.Early
end
