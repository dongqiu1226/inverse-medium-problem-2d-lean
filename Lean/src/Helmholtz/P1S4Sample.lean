import Helmholtz.P1S4Spectra

/-! Lemma 4.7, C. If a filtered factor is larger than the
polynomially rescaled error tolerance, at least one physical
sample beats the unscaled tolerance in every factor. -/
noncomputable section
open Set MeasureTheory Helmholtz.Data Helmholtz.P1S4Mode
open Helmholtz.P1S4Sieve
namespace Helmholtz.P1S4Mask

variable {Ω : Set Plane} {U G : ℝ} {a b f : Func} {H : Plane → Func}

theorem Filtered.sample (ha : Filtered U a) (hf : Data Ω U f)
    (hk : IsCompact Ω) (hu : 1 ≤ U) (ho : volume.real Ω ≤ U) (hg : 0 ≤ G)
    (z : Plane) (h : U^4*G < ‖input a f z‖) :
    ∃ u ∈ Ω, G < ‖row a u z‖ ∧ G < ‖f u‖ := by
  have hp := zero_le_one.trans hu
  have h₁ : volume.real Ω * (U*G) ≤ U^4*G := by
    calc
      _ ≤ U*(U*G) := mul_le_mul_of_nonneg_right ho (by positivity)
      _ = U^2*G := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hu (by decide : 2 ≤ 4)) hg
  obtain ⟨u,hu',h₂⟩ := witness (f:=fun u => row a u z * f u)
    hk.measurableSet hk.measure_lt_top.ne
    (fun u h' => by simp [hf.support u h']) (h₁.trans_lt h)
  exact ⟨u,hu',product (ha.kernel u z) (hf.bound u) h₂⟩

theorem Raw.sample (hH : Raw Ω U H) (ha : Filtered U a) (hb : Filtered U b)
    (hk : IsCompact Ω) (hu : 1 ≤ U) (ho : volume.real Ω ≤ U) (hg : 0 ≤ G)
    (z y : Plane) (h : U^4*G < ‖middle a b H z y‖) :
    ∃ u ∈ Ω, ∃ v ∈ Ω, G < ‖row a z u‖ ∧ G < ‖row b v y‖ ∧ G < ‖H u v‖ := by
  have hp := zero_le_one.trans hu
  have h₁ : volume.real Ω * (volume.real Ω * (U^2*G)) ≤ U^4*G := by
    calc
      _ = (volume.real Ω)^2 * (U^2*G) := by ring
      _ ≤ U^2 * (U^2*G) := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) ho _) (by positivity)
      _ = _ := by ring
  unfold middle output right input at h
  simp_rw [← integral_const_mul] at h
  obtain ⟨u,hu',v,hv',h₂⟩ := witness_pair
    (f:=fun u v => row a z u * (row b v y * H u v))
    hk.measurableSet hk.measure_lt_top.ne hk.measurableSet hk.measure_lt_top.ne
    (fun u v h' => by simp [hH.support u v h']) (h₁.trans_lt h)
  rw [← mul_assoc] at h₂
  exact ⟨u,hu',v,hv',triple (ha.kernel z u) (hb.kernel v y) (hH.bound u v) h₂⟩

#print axioms Filtered.sample
#print axioms Raw.sample
end Helmholtz.P1S4Mask
end
