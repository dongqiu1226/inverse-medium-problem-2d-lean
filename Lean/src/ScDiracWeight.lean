import ScSpectralBoxes
import ShellTail

/-!
Lemma 4.2, lines 893–896. A majorant for regularized point
sources in physical frequency coordinates. All changes of scale
are evaluated on balls, so the planar Jacobian is explicit.
The old disk estimate applies at h ξ, not at ξ.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Metric Helmholtz.Nontrapping.EscapeGraph


def frequencyDisk (h : ℝ) (n : ℕ) (ξ : Plane) :=
  diskWeight (0:Plane) n (h • ξ)

variable {h : ℝ}

theorem scaled_disk (hh : 0 < h) (n : ℕ) :
    frequencyDisk h n = (closedBall (0:Plane) ((2:ℝ)^n/h)).indicator
      (fun _ ↦ 8*((1:ℝ)/8)^n) := by
  funext ξ
  have he : h • ξ ∈ closedBall (0:Plane) ((2:ℝ)^n) ↔
      ξ ∈ closedBall (0:Plane) ((2:ℝ)^n/h) := by
    rw [mem_closedBall,mem_closedBall,dist_zero_right,dist_zero_right,
      norm_smul,Real.norm_eq_abs,abs_of_pos hh,le_div_iff₀ hh,mul_comm h]
  unfold frequencyDisk diskWeight
  by_cases hx : h • ξ ∈ closedBall (0:Plane) ((2:ℝ)^n)
  · rw [indicator_of_mem hx,indicator_of_mem (he.mp hx)]
  · rw [indicator_of_notMem hx,indicator_of_notMem (mt he.mpr hx)]

theorem scaled_disk_mass (hh : 0 < h) (n : ℕ) :
    Integrable (frequencyDisk h n) ∧
    (∫ ξ, frequencyDisk h n ξ) = (h⁻¹)^2*(8*diskArea*((1:ℝ)/2)^n) := by
  rw [scaled_disk hh]
  have hi : IntegrableOn (fun _ : Plane ↦ 8*((1:ℝ)/8)^n)
      (closedBall 0 ((2:ℝ)^n/h)) :=
    continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  refine ⟨hi.integrable_indicator measurableSet_closedBall,?_⟩
  have ha : (volume (closedBall (0:Plane) ((2:ℝ)^n/h))).toReal =
      ((2:ℝ)^n/h)^2 * diskArea := by
    rw [Measure.addHaar_closedBall _ _ (by positivity : 0 ≤ (2:ℝ)^n/h),ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    simp [diskArea,Plane]
  have he : ((2:ℝ)^n)^2 * ((1:ℝ)/8)^n = ((1:ℝ)/2)^n := by
    rw [← pow_mul,Nat.mul_comm,pow_mul,← mul_pow]
    norm_num
  rw [integral_indicator measurableSet_closedBall,setIntegral_const,Measure.real,
    ha,smul_eq_mul,← he]
  rw [div_eq_mul_inv]
  ring

def phaseMajorant (h : ℝ) (ξ : Plane) := ∑' n, frequencyDisk h n ξ

theorem majorant_mass (hh : 0 < h) :
    Integrable (phaseMajorant h) ∧
    (∫ ξ, phaseMajorant h ξ) = (h⁻¹)^2 * (16*diskArea) := by
  have hi := fun n ↦ (scaled_disk_mass hh n).1
  have hs : Summable (fun n ↦ ∫ ξ, ‖frequencyDisk h n ξ‖) := by
    have he (n : ℕ) : (∫ ξ, ‖frequencyDisk h n ξ‖) =
        (h⁻¹)^2*(8*diskArea*((1:ℝ)/2)^n) := by
      have hp (ξ : Plane) : 0 ≤ frequencyDisk h n ξ := disk_nonneg 0 n _
      simp_rw [Real.norm_eq_abs,abs_of_nonneg (hp _)]
      exact (scaled_disk_mass hh n).2
    simp_rw [he]
    exact ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1:ℝ)/2 < 1)).mul_left _).mul_left _
  have he : (∫ ξ, phaseMajorant h ξ) = (h⁻¹)^2 * (16*diskArea) := by
    change (∫ ξ, ∑' n, frequencyDisk h n ξ) = _
    rw [← integral_tsum_of_summable_integral_norm hi hs]
    simp_rw [fun n => (scaled_disk_mass hh n).2]
    rw [tsum_mul_left,tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1:ℝ)/2 < 1)]
    ring
  refine ⟨?_,he⟩
  by_contra hbad
  have hpos : 0 < diskArea := ENNReal.toReal_pos
    (measure_closedBall_pos volume (0:Plane) zero_lt_one).ne' measure_closedBall_lt_top.ne
  rw [integral_undef hbad] at he
  exact (show 0 < (h⁻¹)^2 * (16*diskArea) by positivity).ne he

def bessel (h : ℝ) (m : ℕ) (ξ : Plane) :=
  (1 / (1+‖scaled h ξ‖^2))^(m+1)

theorem bessel_continuous (h : ℝ) (m : ℕ) : Continuous (bessel h m) := by
  unfold bessel scaled
  exact (continuous_const.div (by fun_prop) (by intro ξ; positivity)).pow _

theorem bessel_pos (h : ℝ) (m : ℕ) (ξ : Plane) : 0 < bessel h m ξ := by
  unfold bessel
  positivity

theorem bessel_one (h : ℝ) (m : ℕ) (ξ : Plane) : bessel h m ξ ≤ 1 := by
  unfold bessel
  exact pow_le_one₀ (by positivity) (one_div_le_one_div_of_le zero_lt_one
    (le_add_of_nonneg_right (sq_nonneg _)) |>.trans_eq (by norm_num))

theorem bessel_dominant (h : ℝ) (ξ : Plane) :
    bessel h 0 ξ ^ 2 ≤ 4*phaseMajorant h ξ := by
  have hm : radialTail ‖h • ξ‖ ≤ phaseMajorant h ξ := by
    simpa only [dist_zero_left,phaseMajorant,frequencyDisk] using
      disk_majorizes 0 (h • ξ)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by norm_num))
  have ht : ‖h • ξ‖ ≤ ‖scaled h ξ‖ := by
    rw [scaled,mul_smul,norm_smul (2*Real.pi),Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 2*Real.pi)]
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.pi_gt_three])
  have hs : (1+‖h • ξ‖)^2 ≤ 2*(1+‖scaled h ξ‖^2) := by
    nlinarith [sq_nonneg (1-‖h • ξ‖),pow_le_pow_left₀ (norm_nonneg _) ht 2]
  have h₁ := pow_le_pow_left₀ (sq_nonneg _) hs 2
  have h₂ : (1+‖h • ξ‖)^3 ≤ (1+‖h • ξ‖)^4 :=
    pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (by norm_num)
  rw [bessel,radialTail,show 0+1=1 by rfl,pow_one,div_pow,one_pow,
    ← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem angular_scaling (hh : 0 < h) (ξ : Plane) :
    ‖scaled 1 ξ‖ = h⁻¹ * ‖scaled h ξ‖ := by
  have he : scaled h ξ = h • scaled 1 ξ := by
    rw [scaled,scaled,mul_one,smul_smul,mul_comm h]
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hh,inv_mul_cancel_left₀ hh.ne']

theorem derivative_weight (hh : 0 < h) {k m : ℕ} (hk : k ≤ m) (ξ : Plane) :
    ‖scaled 1 ξ‖^k * bessel h m ξ ≤ (h⁻¹)^k * bessel h 0 ξ := by
  have hp : 1 ≤ 1+‖scaled h ξ‖^2 := le_add_of_nonneg_right (sq_nonneg _)
  have hu : ‖scaled h ξ‖ ≤ 1+‖scaled h ξ‖^2 := by nlinarith [sq_nonneg (1-‖scaled h ξ‖)]
  have hv := (pow_le_pow_left₀ (norm_nonneg _) hu k).trans (pow_le_pow_right₀ hp hk)
  rw [angular_scaling hh,mul_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [bessel,bessel,pow_succ,pow_one]
  refine (mul_le_mul_of_nonneg_right hv (by positivity)).trans_eq ?_
  rw [← mul_assoc,← mul_pow,one_div,mul_inv_cancel₀ (by positivity),one_pow,one_mul]

#print axioms scaled_disk
#print axioms scaled_disk_mass
#print axioms majorant_mass
#print axioms bessel_continuous
#print axioms bessel_pos
#print axioms bessel_one
#print axioms bessel_dominant
#print axioms angular_scaling
#print axioms derivative_weight

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
