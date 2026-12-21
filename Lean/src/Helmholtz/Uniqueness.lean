import Helmholtz.Data
import Helmholtz.Radius

/-!
Consequences at fixed finite K, manuscript 216 and 283. The argument only
uses estimates for strictly positive tolerances. In particular it never
evaluates logBudget at zero in the totalised real field.
-/
noncomputable section
open MeasureTheory Set Filter Helmholtz2D.Radius Helmholtz.Data
open scoped Topology

namespace Helmholtz.Uniqueness

theorem radius_limit {K : ℝ} (hk : 0 < K) :
    Tendsto (radius K) (𝓝[>] 0) atTop := by
  refine tendsto_atTop.mpr ?_
  intro A
  obtain ⟨d, hd, h⟩ := arbitrarily_large hk (lt_of_lt_of_le zero_lt_one (le_max_right A 1))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)]
    with δ hδ hlt
  exact (le_max_left A 1).trans (h δ hδ (le_of_lt hlt))

theorem error_vanishes {K s : ℝ} (hk : 0 < K) (hs : 0 < s) :
    Tendsto (fun δ : ℝ => radius K δ ^ (-s)) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_rpow_neg_atTop hs).comp (radius_limit hk)

/-- Handles either a linear error or the nonlinear two-term simple-metric error. -/
theorem vanishing_estimate {a b : Medium} {C K s : ℝ} {f : ℝ → ℝ}
    (hk : 0 < K) (hs : 0 < s) (hf : Tendsto f (𝓝[>] 0) (𝓝 0))
    (est : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      energyError a b ≤ C * (f δ + radius K δ ^ (-s))) :
    a.n = b.n := by
  have ht := (hf.add (error_vanishes hk hs)).const_mul C
  have hz := ge_of_tendsto ht est
  rw [add_zero, mul_zero] at hz
  exact pointwise_of_zero (le_antisymm hz (norm_nonneg _))

/-- Lines 193–216. C does not depend on δ. -/
theorem from_window {a b : Medium} {F : Forward} {C K s A : ℝ} {I : Set ℝ}
    (hk : 0 < K) (hs : 0 < s)
    (stability : ∀ δ : ℝ, 0 < δ → onSet F I δ a b →
      energyError a b ≤ C * (A * δ + radius K δ ^ (-s)))
    (data : ∀ k ∈ I, F a k = F b k) : a.n = b.n := by
  have hid : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun δ : ℝ => A * δ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using hid.const_mul A
  apply vanishing_estimate (C := C) hk hs ht
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  apply stability δ hδ
  intro k hki
  have hd : 0 < δ := hδ
  simpa only [mismatch, data k hki, sub_self, norm_zero] using hd.le

/-- Line 283. Agreement almost everywhere in the measured band is enough. -/
theorem from_mean {a b : Medium} {F : Forward} {C K s α β : ℝ}
    (hk : 0 < K) (hs : 0 < s) (hα : 0 < α) (hβ : 0 < β)
    (stability : ∀ δ : ℝ, 0 < δ → onMean F K δ a b →
      energyError a b ≤ C * (((δ / K) ^ α + δ ^ β) + radius K δ ^ (-s)))
    (data : ∀ᵐ k ∂volume.restrict (band K), F a k = F b k) : a.n = b.n := by
  have he : mean (mismatch F a b) K = 0 := by
    unfold mean
    have hz : (∫ k in band K, mismatch F a b k) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [data] with k h
      simp [mismatch, h]
    rw [hz, mul_zero]
  have hid : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hdiv : Tendsto (fun δ : ℝ => δ / K) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_div] using hid.div_const K
  have ht := (hdiv.rpow_const_nhds_zero hα).add (hid.rpow_const_nhds_zero hβ)
  rw [add_zero] at ht
  apply vanishing_estimate (C := C) hk hs ht
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact stability δ hδ (show mean (mismatch F a b) K ≤ δ from he.trans_le (le_of_lt hδ))

#print axioms radius_limit
#print axioms error_vanishes
#print axioms vanishing_estimate
#print axioms from_window
#print axioms from_mean

end Helmholtz.Uniqueness
end
