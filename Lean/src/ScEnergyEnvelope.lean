import ScTimePair

/-!
Lines 913–914 and 957–960. Integrable majorant on the
full energy axis. The order-two estimate suffices for the
uniform diagonal bound. Higher orders are retained for the
rapid error in the long-time kernel.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff


def rightTail (x : ℝ) : ℝ := (Ioi (1:ℝ)).indicator (fun t ↦ t^(-2:ℝ)) x

def energyEnvelope (a b : ℝ) (x : ℝ) : ℝ :=
  (Icc (a^2) (b^2)).indicator (fun _ ↦ (1:ℝ)) x +
    ((Icc (-1:ℝ) 1).indicator (fun _ ↦ (1:ℝ)) x + rightTail x + rightTail (-x))

theorem tail_nonnegative (x : ℝ) : 0 ≤ rightTail x := by
  unfold rightTail
  by_cases h : 1 < x
  · rw [indicator_of_mem (show x ∈ Ioi (1:ℝ) from h)]
    have := zero_lt_one.trans h
    positivity
  rw [indicator_of_notMem (show x ∉ Ioi (1:ℝ) from h)]
  <;> exact le_rfl

theorem energy_envelope_integrable (a b : ℝ) : Integrable (energyEnvelope a b) := by
  have ht : Integrable rightTail := by
    unfold rightTail
    exact (integrable_indicator_iff measurableSet_Ioi).mpr
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) zero_lt_one)
  have hi (u v : ℝ) : Integrable ((Icc u v).indicator (fun _ ↦ (1:ℝ))) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (continuous_const.continuousOn.integrableOn_compact isCompact_Icc)
  exact (hi _ _).add (((hi _ _).add ht).add ht.comp_neg)

theorem energy_envelope_lower (a b x : ℝ) :
    (1+|x|)^(-2:ℝ) ≤ energyEnvelope a b x ∧
      (x ∈ Icc (a^2) (b^2) → 1 ≤ energyEnvelope a b x) := by
  have h₁ : 0 ≤ (Icc (a^2) (b^2)).indicator (fun _ ↦ (1:ℝ)) x := by
    by_cases hx : x ∈ Icc (a^2) (b^2) <;> simp [hx]
  have h₂ : 0 ≤ (Icc (-1:ℝ) 1).indicator (fun _ ↦ (1:ℝ)) x := by
    by_cases hx : x ∈ Icc (-1:ℝ) 1 <;> simp [hx]
  have h₃ := tail_nonnegative x
  have h₄ := tail_nonnegative (-x)
  unfold energyEnvelope
  constructor
  · rcases le_or_gt |x| 1 with hx | hx
    · rw [indicator_of_mem (show x ∈ Icc (-1:ℝ) 1 from abs_le.mp hx)]
      have h : (1+|x|)^(-2:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
        (by linarith [abs_nonneg x]) (by norm_num)
      linarith only [h,h₁,h₃,h₄]
    have hb : (1+|x|)^(-2:ℝ) ≤ |x|^(-2:ℝ) :=
      Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans hx)
        (le_add_of_nonneg_left zero_le_one) (by norm_num)
    rcases le_total 0 x with hp | hp
    · rw [abs_of_nonneg hp] at hx hb ⊢
      have h : rightTail x = x^(-2:ℝ) := indicator_of_mem (show x ∈ Ioi (1:ℝ) from hx) _
      linarith only [h,hb,h₁,h₂,h₄]
    · rw [abs_of_nonpos hp] at hx hb ⊢
      have h : rightTail (-x) = (-x)^(-2:ℝ) :=
        indicator_of_mem (show -x ∈ Ioi (1:ℝ) from hx) _
      linarith only [h,hb,h₁,h₂,h₃]
  · intro hx
    rw [indicator_of_mem hx]
    linarith only [h₂,h₃,h₄]

theorem energy_envelope_nn (a b x : ℝ) : 0 ≤ energyEnvelope a b x :=
  (show 0 ≤ (1+|x|)^(-2:ℝ) by positivity).trans (energy_envelope_lower a b x).1

#print axioms tail_nonnegative
#print axioms energy_envelope_integrable
#print axioms energy_envelope_lower
#print axioms energy_envelope_nn

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
