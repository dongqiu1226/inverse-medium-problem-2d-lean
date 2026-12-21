import CnJacobi

/-!
Lemma 3.2, lines 643–648. The source radii range over [4,5]. Keep a fixed
intermediate radius 4 and a disk of radius 9/8. Consequently all constants
are uniform over the annulus and the whole interior disk.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison

open Helmholtz.Optimality.AngularParity.Disk (pointKernel cylindrical signedFactor)
open Helmholtz.Optimality.AngularParity.Disk.Wide
open Helmholtz.Radial.SignedGraf (band in_band band_step cost sourceMode weighted moments density)


def decay : ℝ := geometric (9/32)
def columnCost (a : ℝ) := scaleLoss 4 (9/32) / Real.sqrt a
def tailCost (a : ℝ) := 2 * columnCost a / (1-decay)

theorem decay_pos : 0 < decay := geometric_pos _
theorem decay_lt : decay < 1 := geometric_lt (by norm_num) (by norm_num)

theorem columnCost_pos {a : ℝ} (ha : 0 < a) : 0 < columnCost a :=
  div_pos (scale_positive (by norm_num) (by norm_num)) (Real.sqrt_pos.mpr ha)

theorem tailCost_pos {a : ℝ} (ha : 0 < a) : 0 < tailCost a :=
  div_pos (mul_pos (by norm_num) (columnCost_pos ha)) (sub_pos.mpr decay_lt)

variable {H : Profile} {a k b : ℝ} {x : Plane}

theorem column_small (h : Nicholson H) (ha : 0 < a) (hk : a ≤ k) (hb : 4 ≤ b)
    (hx : ‖x‖ ≤ 9/8) {j : ℤ} (hj : 16*k ≤ (j.natAbs:ℝ)) :
    ‖freeColumn H k b x j‖ ≤ columnCost a * decay^j.natAbs := by
  have hk₀ := ha.trans_le hk
  have hq : (9:ℝ)/32 < 1 := by norm_num
  have he : splitRatio (9/32)*(k*4) ≤ (j.natAbs:ℝ) :=
    (mul_le_of_le_one_left (by positivity) (ratio_less hq).le).trans (by linarith)
  have hc := compare_product h (by norm_num) hq hk₀ (by norm_num) hb
    (show ‖x‖ ≤ 9/32*4 by linarith) j he
  have hh := mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg k)
  rw [rescale hk₀ (by norm_num) hq] at hh
  rw [columnCost,decay,div_mul_eq_mul_div,le_div_iff₀ (Real.sqrt_pos.mpr ha),mul_comm]
  exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hk) (norm_nonneg _)).trans hh

theorem truncation_step (h : Nicholson H) (ha : 0 < a) (hk : a ≤ k) (hb : 4 ≤ b)
    (hx : ‖x‖ ≤ 9/8) (θ : ℝ) {n : ℕ} (hn : 16*k ≤ (n:ℝ)) :
    ‖truncation H k b θ x (n+1)-truncation H k b θ x n‖ ≤
      2*columnCost a*decay^(n+1) := by
  have hz : -(n:ℤ)-1 ∉ insert ((n:ℤ)+1) (band n) := by
    simp only [Finset.mem_insert,in_band]
    omega
  have hu : (n:ℤ)+1 ∉ band n := by rw [in_band]; omega
  have ht (j : ℤ) (hj : j.natAbs = n+1) :
      ‖phase (-j) θ*freeColumn H k b x j‖ ≤ columnCost a*decay^(n+1) := by
    rw [norm_mul,phase_norm,one_mul,← hj]
    exact column_small h ha hk hb hx (by rw [hj]; push_cast; linarith)
  rw [truncation,truncation,band_step,Finset.sum_insert hz,Finset.sum_insert hu,
    ← add_assoc,add_sub_cancel_right]
  apply (norm_add_le _ _).trans
  rw [mul_assoc,two_mul]
  exact add_le_add (ht _ (by omega)) (ht _ (by omega))

theorem bands_cofinal : Tendsto band atTop atTop := by
  apply tendsto_atTop.2
  intro s
  filter_upwards [eventually_ge_atTop (s.sup Int.natAbs)] with n hn
  intro j hj
  exact in_band.mpr ((Finset.le_sup hj).trans hn)

theorem truncation_limit (hg : InteriorGraf H k b) (hx : ‖x‖ < b) (θ : ℝ) :
    Tendsto (truncation H k b θ x) atTop (𝓝 (pointKernel H k b θ x)) := by
  have h : HasSum (fun j ↦ phase (-j) θ*freeColumn H k b x j) (pointKernel H k b θ x) := by
    simpa only [character_phase,freeColumn] using hg θ x hx
  exact (show Tendsto (fun s : Finset ℤ ↦ ∑ j ∈ s, phase (-j) θ*freeColumn H k b x j)
    atTop (𝓝 (pointKernel H k b θ x)) from h).comp bands_cofinal

#print axioms decay_pos
#print axioms decay_lt
#print axioms columnCost_pos
#print axioms tailCost_pos
#print axioms column_small
#print axioms truncation_step
#print axioms bands_cofinal
#print axioms truncation_limit

end Helmholtz.Direct.Comparison
end
