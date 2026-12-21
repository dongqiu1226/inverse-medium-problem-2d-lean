import HourEFourier

/-! The two components of the shifted difference of physical unit
directions. Its norm dominates both the radial mismatch and the
projection onto the direction of the mean angle. The latter is
independent of k after translation by the carrier. -/
noncomputable section
namespace Helmholtz.P1S5Flow.Perturb
open Set MeasureTheory Filter Helmholtz.Data
open Helmholtz.Concentration (hat direction)
open Helmholtz.Concentration.BTwo (direction_unit)
open Helmholtz.Concentration.Lines.Endpoint (circlePoint)
open Helmholtz.Concentration.P1S5Geometry (circle_difference arc_distance)
open Helmholtz.P1ChordArea (Pair)
open scoped Real
set_option maxHeartbeats 1800000

def transferE (k : ℝ) (x : Pair) := k • (direction x.1-direction x.2)

def radialE (k s : ℝ) := 2*k*Real.sin (s/2)

theorem directionE_circle (s : ℝ) : direction s = circlePoint 1 s := by
  ext i
  fin_cases i
  · change Real.cos s = 1*Real.cos (s/1)
    simp
  · change Real.sin s = 1*Real.sin (s/1)
    simp

theorem directionE_cont : Continuous direction := by
  apply LipschitzWith.continuous (K:=1)
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  simpa [dist_eq_norm,directionE_circle,Real.norm_eq_abs] using arc_distance zero_lt_one x y

theorem directionE_inner (x y : ℝ) : inner ℝ (direction x) (direction y) = Real.cos (x-y) := by
  simp only [PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply,Real.cos_sub]
  rfl

theorem transferE_cont (k : ℝ) : Continuous (transferE k) :=
  (continuous_const (y := k)).smul ((directionE_cont.comp continuous_fst).sub
    (directionE_cont.comp continuous_snd))

theorem transferE_period (k y : ℝ) :
    Function.Periodic (fun s => transferE k (s,y)) (2*π) := by
  intro x
  simp only [transferE,direction,Real.cos_add_two_pi,Real.sin_add_two_pi]

variable {k N H s : ℝ}

theorem transferE_norm (hk : 0 ≤ k) (hs : s ∈ angles) (y : ℝ) :
    ‖transferE k (s+y,y)‖ = radialE k s := by
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hs.1] : 0 ≤ s/2)
    (by linarith [hs.2])
  simp only [transferE,norm_smul,Real.norm_eq_abs,abs_of_nonneg hk,directionE_circle,
    circle_difference zero_lt_one,div_one,add_sub_cancel_right,abs_of_nonneg hsin,radialE]
  ring

theorem transferE_projection (k s y : ℝ) :
    inner ℝ (direction (y+s/2)) (transferE k (s+y,y)) = 0 := by
  simp only [transferE,real_inner_smul_right,inner_sub_right,directionE_inner]
  rw [show y+s/2-(s+y) = -(s/2) by ring,show y+s/2-y = s/2 by ring,
    Real.cos_neg,sub_self,mul_zero]

theorem transferE_decay (h : decayE H) (hk : 0 ≤ k) (hs : s ∈ angles) (y t : ℝ)
    (ht : |t| = N) :
    ‖hat bumpE (transferE k (s+y,y)-carrierE t)‖^2 ≤
      H^2 * windowE (radialE k s-N) * windowE (N*Real.cos (y+s/2)) := by
  apply decayE_split h
  · simpa only [transferE_norm hk hs,carrierE_norm,ht] using
      abs_norm_sub_norm_le (transferE k (s+y,y)) (carrierE t)
  · have hh := abs_real_inner_le_norm (direction (y+s/2)) (transferE k (s+y,y)-carrierE t)
    rw [inner_sub_right,transferE_projection,carrierE_value,zero_sub,abs_neg,direction_unit,
      one_mul,abs_mul,ht] at hh
    have hn : 0 ≤ N := ht ▸ abs_nonneg t
    rw [abs_mul,abs_of_nonneg hn]
    exact hh

theorem avgE_square {z w : ℂ} {A : ℝ} (hz : ‖z‖^2 ≤ A) (hw : ‖w‖^2 ≤ A) :
    ‖(z+w)/2‖^2 ≤ A := by
  rw [norm_div,Complex.norm_ofNat]
  refine (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
    (norm_add_le z w) (by norm_num : (0:ℝ) ≤ 2)) 2).trans ?_
  nlinarith [sq_nonneg (‖z‖-‖w‖)]

theorem oscillatoryE_pointwise (h : decayE H) (hk : 0 ≤ k) (hn : 0 < N)
    (hs : s ∈ angles) (y : ℝ) :
    ‖transE (oscillatory N) (transferE k (s+y,y))‖^2 ≤
      H^2 * windowE (radialE k s-N) * windowE (N*Real.cos (y+s/2)) := by
  rw [oscillatoryE_hat]
  exact avgE_square (transferE_decay h hk hs y N (abs_of_pos hn))
    (transferE_decay h hk hs y (-N) ((abs_neg _).trans (abs_of_pos hn)))

theorem localizedE_pointwise (h : decayE H) (hk : 0 ≤ k) (hn : 0 < N)
    (hs : s ∈ angles) (y : ℝ) :
    ‖transE (localized N) (transferE k (s+y,y))‖^2 ≤
      (H^2/N^4) * windowE (radialE (k/N) s) := by
  let ξ := transferE k (s+y,y)
  have he : radialE (k/N) s = ‖N⁻¹ • ξ‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),transferE_norm hk hs]
    unfold radialE
    ring
  have hd := decayE_split h (ξ:=N⁻¹ • ξ) (r:=radialE (k/N) s) (s:=0)
    (by rw [he,abs_of_nonneg (norm_nonneg _)]) (by rw [abs_zero]; exact norm_nonneg _)
  rw [show windowE 0 = 1 by norm_num [windowE],mul_one] at hd
  rw [localizedE_hat hn,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (N^2)⁻¹),
    mul_pow]
  refine (mul_le_mul_of_nonneg_left hd (sq_nonneg _)).trans_eq ?_
  field_simp

end Helmholtz.P1S5Flow.Perturb
end
