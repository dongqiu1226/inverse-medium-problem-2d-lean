import HourDiskSymbol
import HourARecovery

/- From the measured spectral window to the mixed density in Lemma
4.7. The output row costs h⁻¹, and density normalization costs h⁻².
Thus order 11 in the input row still gives order 8 in the comparison. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Causal
open Set MeasureTheory Filter
open scoped Topology Real InnerProduct
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Helmholtz.Paper.SmoothRows (gram)
open Helmholtz.Radial.Circle (CircleL2)
variable {h a b A C F K E : ℝ} {χ ω : ℝ → ℝ} {R U s : ResolvingRows}
    {m : Plane → ℝ} {X : Kernel}

def densityCost (F C K : ℝ) := F * ((C*K/(2*π))/(4*π))

theorem density_replace (hh : 0 < h) (r u v : CircleL2)
    (hu : ‖r‖ ≤ C/h) (hv : ‖u-v‖ ≤ K*h^11) (hc : 0 ≤ C)
    (hχ : |χ E| ≤ F) :
    ‖(χ E:ℂ)*densityPair h r u - (χ E:ℂ)*densityPair h r v‖ ≤ densityCost F C K*h^8 := by
  have hf := (abs_nonneg _).trans hχ
  rw [← mul_sub,densityPair,densityPair,gram,gram,← sub_div,← sub_div,← inner_sub_right,
    norm_mul,norm_div,norm_div,Complex.norm_real,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_of_nonneg (by positivity : 0 ≤ 2*π),
    Real.norm_of_nonneg (by positivity : 0 ≤ 4*π*h^2)]
  have hi := (norm_inner_le_norm (𝕜 := ℂ) r (u-v)).trans
    (mul_le_mul hu hv (norm_nonneg _) (by positivity))
  calc
    _ ≤ F*((C/h*(K*h^11)/(2*π))/(4*π*h^2)) := by gcongr
    _ = _ := by unfold densityCost;field_simp <;> ring

theorem replace_disk (hh : 0 < h) (hk : 0 ≤ K) (hc : 0 ≤ C) (hχ : ∀ E, |χ E| ≤ F)
    (hr : ∀ E ∈ Icc (a^2) (b^2), ∀ x, ‖R E x‖ ≤ C/h)
    (hu : ∀ E ∈ Icc (a^2) (b^2), χ E ≠ 0 → ∀ y : Plane, ‖y‖ ≤ 2 →
      ‖arrivals h m s E y - U E y‖ ≤ K*h^11)
    (hx : windowLoss a b h 7 A χ ω R U X) (Ω : Set Plane) :
    DiskDensity a b h (densityCost F C K+A) χ ω Ω R s m X := by
  intro E he x _ y hy
  have hp : ‖factor h χ R s m E x y - (χ E:ℂ)*densityPair h (R E x) (U E y)‖ ≤
      densityCost F C K*h^8 := by
    by_cases hz : χ E = 0
    · have hf := (abs_nonneg _).trans (hχ E)
      simp only [factor,hz,Complex.ofReal_zero,zero_mul,sub_zero,norm_zero]
      unfold densityCost
      positivity
    exact density_replace hh _ _ _ (hr E he x) (hu E he hz y hy) hc (hχ E)
  have ht := hx.1 E he x y
  rw [show (7:ℝ)+1 = ((8:ℕ):ℝ) by norm_num,Real.rpow_natCast] at ht
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hp ht)
end Helmholtz.Nontrapping.ShellGain.Causal
end
