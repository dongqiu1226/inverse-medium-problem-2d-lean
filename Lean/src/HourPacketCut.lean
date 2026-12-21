import HourReturnPair
import Helmholtz.P1S4Moment
import Helmholtz.ScaleIteration

/- Left-quantized rows are not compactly supported in the integration
variable. Obtain arbitrary L² tail gains from the uniform row moments,
before using the sharp disk resolvent. -/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open MeasureTheory Set Filter
open scoped Real Topology
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.P1S4Actual (Pure moment fixedRow)
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball)
open Helmholtz.P1Short (envelope weightZ)
open Helmholtz.Nontrapping.EscapeGraph (mask_norm)

def compactRow (S : ℝ) (b : Symbol) (h : ℝ) (x : Plane) :=
  restrictDisk S (fixedRow b h x)

theorem compact_inside (S : ℝ) (b : Symbol) (h : ℝ) (x : Plane) :
    Inside S (compactRow S b h x) := by
  filter_upwards [restrictDisk_ae S (fixedRow b h x)] with y hy hn
  exact hy.trans (indicator_of_notMem hn _)

theorem compact_norm (S : ℝ) (b : Symbol) (h : ℝ) (x : Plane) :
    ‖compactRow S b h x‖ ≤ ‖fixedRow b h x‖ :=
  mask_norm _ measurableSet_ball _

theorem tail_point {S h C : ℝ} {x y : Plane} {b : Symbol} (hc : 0 < C)
    (hh : 0 < h) (hx : ‖x‖ + 1 ≤ S) (hy : y ∉ ball S)
    (he : Helmholtz.P1S4Actual.moment b h 0 x y ≤ envelope (2*π*h) C (y-x)) (n : ℕ) :
    ‖fixedRow b h x y‖^2 ≤
      (C*h^(2*n)) * Helmholtz.P1S4Actual.moment b h (2*n+2) x y := by
  have hl : 1 ≤ ‖y-x‖ := by
    have hs : S ≤ ‖y‖ := not_lt.mp (mt mem_ball.mpr hy)
    linarith [norm_sub_norm_le y x]
  have hz : ‖fixedRow b h x y‖ ≤ (h⁻¹)^2*C := by
    simp only [Helmholtz.P1S4Actual.moment,pow_zero,one_mul,envelope] at he
    have ht : 2*π*h ≥ h := by nlinarith [Real.pi_gt_three]
    refine he.trans ((mul_le_of_le_one_right (by positivity) ?_).trans ?_)
    · exact Real.rpow_le_one_of_one_le_of_nonpos
        (le_add_of_nonneg_right (norm_nonneg _)) (by norm_num)
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        ((inv_le_inv₀ (by positivity) hh).mpr ht) 2) hc.le
  have hu : h⁻¹ ≤ 1 + ‖h⁻¹ • (y-x)‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ h⁻¹)]
    exact (le_mul_of_one_le_right (by positivity) hl).trans (le_add_of_nonneg_left zero_le_one)
  have hw := pow_le_pow_left₀ (inv_nonneg.mpr hh.le) hu (2*n+2)
  rw [sq,Helmholtz.P1S4Actual.moment]
  refine (mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans ?_
  calc
    _ = C*h^(2*n) * ((h⁻¹)^(2*n+2) * ‖fixedRow b h x y‖) := by
      simp only [inv_pow,pow_add h (2*n) 2]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
      (by positivity)

theorem compact_tail {b : Symbol} {S : ℝ} (hb : Pure b)
    (hs : ∀ x ∈ footprint b, ‖x‖ + 1 ≤ S) (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ h > 0, ∀ x,
      ‖fixedRow b h x - compactRow S b h x‖ ≤ K * h^n := by
  obtain ⟨C,hC,hc⟩ := hb.moment_ae 0
  obtain ⟨D,hD,hd⟩ := hb.moment_mass (2*n+2)
  refine ⟨Real.sqrt (C*D),by positivity,fun h hh x => ?_⟩
  by_cases hx : x ∈ footprint b
  case neg =>
    have hz : fixedRow b h x = 0 := hb.fixed_zero hh hx
    have hz' : compactRow S b h x = 0 := by
      apply norm_le_zero_iff.mp
      simpa [hz] using compact_norm S b h x
    rw [hz,hz',sub_zero,norm_zero]
    positivity
  have hi := (hd h hh x).1
  let u := fixedRow b h x - compactRow S b h x
  have hu := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [signal_energy,mul_pow,Real.sq_sqrt (by positivity),← pow_mul,Nat.mul_comm n 2]
  refine (integral_mono_ae hu (hi.const_mul (C*h^(2*n))) ?_).trans ?_
  · filter_upwards [Lp.coeFn_sub (fixedRow b h x) (compactRow S b h x),
      restrictDisk_ae S (fixedRow b h x),hc h hh x] with y hy hcut henv
    change ‖(fixedRow b h x - compactRow S b h x : Signal) y‖^2 ≤ _
    rw [hy,Pi.sub_apply,compactRow,hcut]
    by_cases he : y ∈ ball S
    · rw [indicator_of_mem he,sub_self,norm_zero,zero_pow (by decide)]
      unfold Helmholtz.P1S4Actual.moment
      positivity
    rw [indicator_of_notMem he,sub_zero]
    exact tail_point hC hh (hs x hx) he henv n
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hd h hh x).2 (by positivity)).trans_eq
      (by ring)

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
end
