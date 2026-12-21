import CnLogRadius

/-!
Corollary 3.1, lines 733–743. Choose γ and then the threshold ratio.
The use of a floor loses at most one. Taking K₀ into account pays for that
loss before the pair of media or the measured error is known.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison

open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball onBall ball_ae volumeFactor ball_norm)

open Helmholtz.Paper.SmoothRows Helmholtz.Concentration.LocalResolvent

open Helmholtz.Optimality.AngularParity.Disk (ballOne ball_meas)
open Helmholtz.Optimality.AngularParity.Disk.Wide (unitDisk unit_ae unit_inverse inverse_product)

open Helmholtz.Concentration (hat)
open Helmholtz.Concentration.Shortening.Rounding.Trace (powerEnergy power_nn Sobolev)

open Helmholtz.Direct.Interpolation
open Helmholtz.Radial.SignedGraf (Recurrence)


def fraction (C : ℝ) := 1/(2*(1+C))
def majorRadius (K₀ C₀ γ : ℝ) := max 2 (4*max C₀ (1/K₀)/γ)
def order (γ K L : ℝ) := ⌊γ*(Q K L-K)⌋₊

variable {K₀ K C₀ C γ L : ℝ}

theorem fraction_pos (hC : 0 < C) : 0 < fraction C := by unfold fraction; positivity

theorem fraction_lt (hC : 0 < C) : fraction C < 1 := by
  rw [fraction,div_lt_iff₀ (by positivity)]
  linarith

theorem fraction_small (hC : 0 < C) : C*fraction C ≤ 1/2 := by
  rw [fraction,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

theorem majorRadius_gt (K₀ C₀ γ : ℝ) : 1 < majorRadius K₀ C₀ γ :=
  lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) (le_max_left _ _)

theorem majorRadius_bounds (hK₀ : 0 < K₀) (hK : K₀ ≤ K) (hγ : 0 < γ)
    (hm : majorRadius K₀ C₀ γ*K ≤ Q K L) :
    2*K ≤ Q K L ∧ C₀*K ≤ γ*Q K L/4 ∧ 1 ≤ γ*Q K L/4 := by
  have hK' := hK₀.trans_le hK
  have h₁ := (mul_le_mul_of_nonneg_right
    (show 2 ≤ majorRadius K₀ C₀ γ from le_max_left _ _) hK'.le).trans hm
  have h₂ := (mul_le_mul_of_nonneg_right
    (show 4*max C₀ (1/K₀)/γ ≤ majorRadius K₀ C₀ γ from le_max_right _ _) hK'.le).trans hm
  rw [div_mul_eq_mul_div,div_le_iff₀ hγ] at h₂
  have hh : max C₀ (1/K₀)*K ≤ γ*Q K L/4 := by linarith
  refine ⟨h₁,(mul_le_mul_of_nonneg_right (le_max_left _ _) hK'.le).trans hh,?_⟩
  have hk : 1 ≤ (1/K₀)*K := by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hK₀,one_mul]
    exact hK
  exact hk.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) hK'.le).trans hh)

theorem order_bounds (hK₀ : 0 < K₀) (hK : K₀ ≤ K) (hγ : 0 < γ) (hγ' : γ < 1)
    (hm : majorRadius K₀ C₀ γ*K ≤ Q K L) (hL : 0 ≤ L) :
    C₀*K ≤ (order γ K L:ℝ) ∧ γ*Q K L/4 ≤ (order γ K L:ℝ) ∧
      (order γ K L:ℝ) ≤ γ*(Q K L-K) ∧ (order γ K L:ℝ) ≤ L ∧
      Q K L ≤ 2*L ∧ 2 ≤ L := by
  obtain ⟨h₁,h₂,h₃⟩ := majorRadius_bounds hK₀ hK hγ hm
  have hk := hK₀.trans_le hK
  have hq := q_upper hk hL
  have h₄ := mul_le_mul_of_nonneg_left h₁ hγ.le
  have h₅ : γ*(Q K L-K) < (order γ K L:ℝ)+1 := Nat.lt_floor_add_one _
  have h₆ : (order γ K L:ℝ) ≤ γ*(Q K L-K) :=
    Nat.floor_le (mul_nonneg hγ.le (sub_nonneg.mpr (q_lower hk hL)))
  have hh := mul_le_of_le_one_left (hk.trans_le (q_lower hk hL)).le hγ'.le
  have h₇ := mul_le_of_le_one_left (sub_nonneg.mpr (q_lower hk hL)) hγ'.le
  exact ⟨by linarith,by linarith,h₆,by linarith,by linarith,by linarith⟩

#print axioms fraction_pos
#print axioms fraction_lt
#print axioms fraction_small
#print axioms majorRadius_gt
#print axioms majorRadius_bounds
#print axioms order_bounds

end Helmholtz.Direct.Comparison
end
