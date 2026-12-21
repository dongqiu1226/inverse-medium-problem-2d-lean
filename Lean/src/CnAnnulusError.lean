import CnAnnulusDecay

/-!
Lemma 3.2. Sum both tails by a finite telescoping comparison and only then
take the limit in Graf's identity. The constant is chosen before the frequency.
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


variable {a : ℝ}

theorem tail_step (a : ℝ) (n : ℕ) :
    tailCost a*decay^(n+1)+2*columnCost a*decay^n = tailCost a*decay^n := by
  have h := (sub_pos.mpr decay_lt).ne'
  rw [tailCost,pow_succ]
  field_simp <;> ring

theorem annular_error {H : Profile} (h : Nicholson H) (hg : GrafFormula H)
    (ha : 0 < a) {k b : ℝ} (hk : a ≤ k) (hb : 4 ≤ b)
    {x : Plane} (hx : ‖x‖ ≤ 9/8) (θ : ℝ) {N : ℕ} (hN : 16*k ≤ (N:ℝ)) :
    ‖pointKernel H k b θ x-truncation H k b θ x N‖ ≤ tailCost a*decay^N := by
  let V := truncation H k b θ x
  have hp := tailCost_pos ha
  have hq := decay_pos
  have h₀ := columnCost_pos ha
  have hh : ∀ n ≥ N, ‖V n-V N‖+tailCost a*decay^n ≤ tailCost a*decay^N := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have hu := norm_add_le (V (n+1)-V n) (V n-V N)
      rw [sub_add_sub_cancel] at hu
      have hb' : ‖V (n+1)-V n‖ ≤ 2*columnCost a*decay^(n+1) :=
        truncation_step h ha hk hb hx θ (hN.trans (by exact_mod_cast hn))
      have he := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hq.le decay_lt.le (Nat.le_succ n))
        (show 0 ≤ 2*columnCost a by positivity)
      linarith only [hu,hb'.trans he,ih,tail_step a n]
  have ht := truncation_limit (hg k b (ha.trans_le hk) (by linarith))
    (show ‖x‖ < b by linarith) θ
  apply le_of_tendsto (ht.sub_const (V N)).norm
  filter_upwards [eventually_ge_atTop N] with n hn
  change ‖V n - V N‖ ≤ _
  linarith only [hh n hn,show 0 ≤ tailCost a*decay^n by positivity]

#print axioms tail_step
#print axioms annular_error

end Helmholtz.Direct.Comparison
end
