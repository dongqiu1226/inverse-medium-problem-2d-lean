import CnAngularMass

/-!
Lemma 2.3 lines 533 and 555–556.
Geometric decay gives every real order of decay with the full k+|j| weight,
including the transition k∼|j|. No rounding of L is needed.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison


variable {q L : ℝ}

def loss (q L : ℝ) := Real.exp (L*Real.log (2*L/(-Real.log q))-L)

theorem loss_positive (q L : ℝ) : 0 < loss q L := Real.exp_pos _

theorem loss_log (hq : 0 < q) (hq' : q < 1) (hL : 0 < L) {u : ℝ} (hu : 0 < u) :
    Real.log (2*u)*L+u*Real.log q ≤ L*Real.log (2*L/(-Real.log q))-L := by
  have hc := neg_pos.mpr (Real.log_neg hq hq')
  have hq0 := (Real.log_neg hq hq').ne
  have ht : (2*u) = 2*L/(-Real.log q) * (-Real.log q*u/L) := by
    field_simp <;> ring
  rw [ht,Real.log_mul (by positivity) (by positivity)]
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (show 0 < -Real.log q*u/L by positivity)) hL.le
  have he : L*(-Real.log q*u/L-1) = -u*Real.log q-L := by
    field_simp <;> ring
  rw [he] at h
  linarith only [h]

theorem geometric_loss (hq : 0 < q) (hq' : q < 1) (hL : 0 < L)
    {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : k ≤ (n:ℝ)) :
    q^n ≤ loss q L * (k+n:ℝ)^(-L) := by
  have hn' := hk.trans_le hn
  have ht : q^n = Real.exp ((n:ℝ)*Real.log q) := by
    rw [Real.exp_nat_mul,Real.exp_log hq]
  have he := loss_log hq hq' hL hn'
  have hm := Real.log_le_log (show 0 < k+n by positivity)
    (show k+n ≤ 2*(n:ℝ) by linarith)
  rw [ht,loss,Real.rpow_def_of_pos (by positivity),← Real.exp_add,Real.exp_le_exp]
  linarith only [he,mul_le_mul_of_nonneg_right hm hL.le]

#print axioms loss_positive
#print axioms loss_log
#print axioms geometric_loss

end Helmholtz.Direct.Comparison
end
