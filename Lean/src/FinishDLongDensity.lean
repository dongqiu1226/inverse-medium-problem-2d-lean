import FinishDLongUniform

/-! In the output density, one row costs h⁻¹ and normalization
costs h⁻². Use order n+4 before replacement and order n+1 after
replacement. This works for a single terminal symbol at every n. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Late
open Set MeasureTheory Filter Causal
open scoped Topology Real InnerProduct
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Helmholtz.Paper.SmoothRows (gram)
open Helmholtz.Radial.Circle (CircleL2)
variable {h a b A C F K E : ℝ} {χ ω : ℝ → ℝ} {R U s : ResolvingRows}
    {m : Plane → ℝ} {X : Kernel}

theorem density_order (n : ℕ) (hh : 0 < h) (r u v : CircleL2)
    (hu : ‖r‖ ≤ C/h) (hv : ‖u-v‖ ≤ K*h^(n+4)) (hc : 0 ≤ C)
    (hχ : |χ E| ≤ F) :
    ‖(χ E:ℂ)*densityPair h r u - (χ E:ℂ)*densityPair h r v‖ ≤ densityCost F C K*h^(n+1) := by
  have hf := (abs_nonneg _).trans hχ
  rw [← mul_sub,densityPair,densityPair,gram,gram,← sub_div,← sub_div,← inner_sub_right,
    norm_mul,norm_div,norm_div,Complex.norm_real,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_of_nonneg (by positivity : 0 ≤ 2*π),
    Real.norm_of_nonneg (by positivity : 0 ≤ 4*π*h^2)]
  have hi := (norm_inner_le_norm (𝕜:=ℂ) r (u-v)).trans
    (mul_le_mul hu hv (norm_nonneg _) (by positivity))
  calc
    _ ≤ F*((C/h*(K*h^(n+4))/(2*π))/(4*π*h^2)) := by gcongr
    _ = _ := by
      unfold densityCost
      rw [pow_add h n 4,pow_succ h n]
      field_simp <;> ring

theorem disk_order (n : ℕ) (hh : 0 < h) (hk : 0 ≤ K) (hc : 0 ≤ C) (hχ : ∀ E, |χ E| ≤ F)
    (hr : ∀ E ∈ Icc (a^2) (b^2), ∀ x, ‖R E x‖ ≤ C/h)
    (hu : ∀ E ∈ Icc (a^2) (b^2), χ E ≠ 0 → ∀ y : Plane, ‖y‖ ≤ 2 →
      ‖arrivals h m s E y - U E y‖ ≤ K*h^(n+4))
    (hx : windowLoss a b h n A χ ω R U X) :
    ∀ E ∈ Icc (a^2) (b^2), ∀ x, ∀ y : Plane, ‖y‖ ≤ 2 →
      ‖factor h χ R s m E x y - timeKernel h ω X E x y‖ ≤
        (densityCost F C K+A)*h^(n+1) := by
  intro E he x y hy
  have hp : ‖factor h χ R s m E x y - (χ E:ℂ)*densityPair h (R E x) (U E y)‖ ≤
      densityCost F C K*h^(n+1) := by
    by_cases hz : χ E = 0
    · have hf := (abs_nonneg _).trans (hχ E)
      simp only [factor,hz,Complex.ofReal_zero,zero_mul,sub_zero,norm_zero]
      unfold densityCost
      positivity
    exact density_order n hh _ _ _ (hr E he x) (hu E he hz y hy) hc (hχ E)
  have ht := hx.1 E he x y
  rw [show (n:ℝ)+1 = ((n+1:ℕ):ℝ) by simp,Real.rpow_natCast] at ht
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hp ht)

section Mask
open Helmholtz.P1S4Actual (Pure)
open Helmholtz.ShortSymbol (Symbol)
variable {X₀ Z : ℝ} {m₀ : ℝ → Plane → ℝ} {B L : Symbol} {l : Plane → ℝ}

theorem masked_time_order (hl : plateau l (21/16) (23/16)) (hL : Pure L) (hh : 0 < h)
    (m₀ : ℝ → Plane → ℝ) (B : Symbol) (χ ω : ℝ → ℝ) (E : ℝ) (x y : Plane) :
    timeKernel h ω (fieldKernel m₀ B (trim l L) χ h) E x y =
      (l y:ℂ)*timeKernel h ω (fieldKernel m₀ B L χ h) E x y := by
  rw [timeKernel,timeKernel,mul_left_comm (l y:ℂ),← integral_const_mul (l y:ℂ)]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  rw [Late.trim_field hl.1 hL hh]
  ring

theorem mask_norm_order (hl : plateau l (21/16) (23/16)) (y : Plane) (v : ℂ) :
    ‖(l y:ℂ)*v‖ ≤ ‖v‖ := by
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hl.2.1 y).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hl.2.1 y).2

theorem masked_window_order (n : ℕ) (hh : 0 < h) (hx : 0 ≤ X₀) (hz : 0 ≤ Z)
    (hl : plateau l (21/16) (23/16)) (hL : Pure L)
    (hd : ∀ E ∈ Icc (a^2) (b^2), ∀ x, ∀ y : Plane, ‖y‖ ≤ 2 →
      ‖factor h χ R s (m₀ h) E x y - timeKernel h ω (fieldKernel m₀ B L χ h) E x y‖ ≤
        X₀*h^(n+1))
    (hw : windowLoss a b h n Z χ ω R U (fieldKernel m₀ B L χ h)) (κ : SpatialKernel) :
    windowLoss a b h n (X₀+Z) χ ω R (maskRow h κ (planeMask l) (m₀ h) s)
      (fieldKernel m₀ B (trim l L) χ h) := by
  constructor
  · intro E hE x y
    rw [Early.masked_density,masked_time_order hl hL hh,← mul_sub]
    by_cases hy : ‖y‖ ≤ 2
    · refine (mask_norm_order hl _ _).trans ((hd E hE x y hy).trans ?_)
      rw [show (n:ℝ)+1 = ((n+1:ℕ):ℝ) by simp,Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hz) (by positivity)
    rw [hl.2.2.2.2 y (by linarith [lt_of_not_ge hy]),Complex.ofReal_zero,zero_mul,norm_zero]
    positivity
  intro E hE x y
  rw [masked_time_order hl hL hh]
  exact (mask_norm_order hl _ _).trans ((widen_loss hw (le_add_of_nonneg_left hx) hh).2 E hE x y)

end Mask
end Helmholtz.Nontrapping.ShellGain.Late
end
