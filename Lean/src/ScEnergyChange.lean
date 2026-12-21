import ScFieldData
import WindowWaveNumber
import ShellObservation

/-!
Lemma 4.7, lines 1103–1107 and 1123.
The energy is E = (h k)². The spectral norm is over dE,
whereas the data norm is over h dk. Preserve the lower
cutoff a > 0 in the scale conversion.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.AngularRows
open Helmholtz.Direct.Cut Helmholtz.Radial.Circle
open Helmholtz.Paper.SmoothRows
open ContinuousLinearMap
open Helmholtz.Nontrapping.EscapeGraph


def waveBand (e : ℝ → ℝ) (a b h : ℝ) := Real.sqrt h * band e a b h

def lowerCut (a h E : ℝ) := Real.sqrt (max (a^2) E)/h

variable {a b h k D : ℝ} {χ : ℝ → ℝ} {G : ℝ → TwoAngles} {Y : BandData a b}

theorem lower_positive (ha : 0 < a) (hh : 0 < h) (E : ℝ) : 0 < lowerCut a h E :=
  div_pos (Real.sqrt_pos.mpr ((pow_pos ha 2).trans_le (le_max_left _ _))) hh

theorem lower_exact (ha : 0 < a) (hh : 0 < h) (hk : a/h ≤ k) :
    lowerCut a h (energyOf h k) = k := by
  have hs : a ≤ h*k := by rw [mul_comm]; exact (div_le_iff₀ hh).mp hk
  rw [lowerCut,energyOf,max_eq_right (pow_le_pow_left₀ ha.le hs 2),
    Real.sqrt_sq (ha.le.trans hs)]
  field_simp [hh.ne']

theorem half_power_square {x : ℝ} (hx : 0 < x) :
    (x^(3/2:ℝ))^2 = x^3 := by
  calc
    _ = x^((3/2:ℝ)*((2:ℕ):ℝ)) := by rw [Real.rpow_mul hx.le,Real.rpow_natCast]
    _ = _ := by
      rw [show (3/2:ℝ)*((2:ℕ):ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]

theorem wave_weight (ha : 0 < a) (hh : 0 < h) (hk : a/h ≤ k)
    (hd : 0 ≤ D) {c : ℝ} (hc : |c| ≤ D) (v : TwoAngles) :
    (2*h^2*k)*‖(c:ℂ) • v‖^2 ≤
      (2*D^2/a^2*h^4)*(k^(3/2:ℝ)*‖v‖)^2 := by
  have hp := (div_pos ha hh).trans_le hk
  have hs : a ≤ h*k := by rw [mul_comm]; exact (div_le_iff₀ hh).mp hk
  have he := half_power_square hp
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,mul_pow,he]
  calc
    _ ≤ (2*h^2*k)*(D^2*‖v‖^2) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hc 2)
        (sq_nonneg _)) (by positivity)
    _ ≤ ((h*k)^2/a^2)*((2*h^2*k)*(D^2*‖v‖^2)) := by
      exact le_mul_of_one_le_left (by positivity)
        ((one_le_div (by positivity : 0 < a^2)).mpr (pow_le_pow_left₀ ha.le hs 2))
    _ = _ := by ring

theorem energy_data_bound (ha : 0 < a) (hab : a ≤ b) (hh : 0 < h)
    (hd : 0 ≤ D) (hw : Continuous χ) (hc : ∀ E ∈ Icc (a^2) (b^2), |χ E| ≤ D)
    (hg : ContinuousOn G (Ioi 0))
    (hy : ∀ᵐ E ∂bandMeasure a b, Y E = (χ E:ℂ) • G (Real.sqrt E/h))
    (e : ℝ → ℝ) (hi : IntegrableOn (fun k ↦ e k ^ 2) (Icc (a/h) (b/h)))
    (he : ∀ k ∈ Icc (a/h) (b/h), k^(3/2:ℝ)*‖G k‖ ≤ |e k|) :
    ‖Y‖ ≤ (Real.sqrt 2 * D / a)*h^(3/2:ℝ)*waveBand e a b h := by
  let F := fun E ↦ ‖(χ E:ℂ) • G (lowerCut a h E)‖^2
  have hF : Continuous F := by
    have ht : Continuous (lowerCut a h) := by unfold lowerCut; fun_prop
    have hG := hg.comp_continuous ht (fun E ↦ lower_positive ha hh E)
    exact ((Complex.continuous_ofReal.comp hw).smul hG).norm.pow 2
  have hZ : ‖Y‖^2 = ∫ E in Icc (a^2) (b^2), F E := by
    rw [square_lp]
    apply integral_congr_ae
    have hm : ∀ᵐ E ∂bandMeasure a b, E ∈ Icc (a^2) (b^2) := ae_restrict_mem measurableSet_Icc
    filter_upwards [hy,hm] with E h1 h2
    simp [F,h1,lowerCut,max_eq_right h2.1]
  have hs : (∫ E in Icc (a^2) (b^2), F E) =
      ∫ k in Icc (a/h) (b/h), (2*h^2*k) * F (energyOf h k) := by
    rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc]
    simpa only [smul_eq_mul] using energy_substitution hh ha.le hab F hF
  have hband : 0 ≤ band e a b h := band_nonneg _ _ _ _
  have hI : 0 ≤ ∫ k in Icc (a/h) (b/h), e k ^ 2 := integral_nonneg (fun _ ↦ sq_nonneg _)
  apply le_of_sq_le_sq _ (by unfold waveBand; positivity)
  rw [hZ,hs]
  calc
    _ ≤ ∫ k in Icc (a/h) (b/h), (2*D^2/a^2*h^4)*(e k)^2 := by
      have hc' : Continuous (fun k ↦ (2*h^2*k) * F (energyOf h k)) := by
        unfold energyOf
        fun_prop
      apply integral_mono_ae (hc'.continuousOn.integrableOn_compact isCompact_Icc) (hi.const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with k hk
      have hp := (div_pos ha hh).trans_le hk.1
      have hlow : a ≤ h*k := by rw [mul_comm]; exact (div_le_iff₀ hh).mp hk.1
      have hhigh : h*k ≤ b := by rw [mul_comm]; exact (le_div_iff₀ hh).mp hk.2
      have hmem : energyOf h k ∈ Icc (a^2) (b^2) :=
        ⟨pow_le_pow_left₀ ha.le hlow 2,pow_le_pow_left₀ (by positivity) hhigh 2⟩
      unfold F
      rw [lower_exact ha hh hk.1]
      refine (wave_weight ha hh hk.1 hd (hc _ hmem) (G k)).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [sq_abs] using pow_le_pow_left₀
        (by positivity : 0 ≤ k^(3/2:ℝ)*‖G k‖) (he k hk) 2
    _ = _ := by
      have hsq := half_power_square hh
      rw [integral_const_mul,waveBand,band,mul_pow,mul_pow,mul_pow,div_pow,mul_pow,
        Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),hsq,Real.sq_sqrt hh.le,
        Real.sq_sqrt hI]
      ring

#print axioms lower_positive
#print axioms lower_exact
#print axioms half_power_square
#print axioms wave_weight
#print axioms energy_data_bound

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
