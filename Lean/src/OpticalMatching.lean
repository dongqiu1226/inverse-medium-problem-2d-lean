import OpticalFlatSource

/-!
Lemma 5.2, source matching on a positive flat collar and a uniform
residual estimate. No expansion at the singular point s=0 is asserted.
-/
noncomputable section
namespace Helmholtz.Simple.OpticalWKB
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real

def seed (r : ℝ) := -(1:ℝ)/8*r⁻¹

theorem seed_deriv {s : ℝ} (hs : 0 < s) (θ : ℝ) :
    HasDerivAt seed (forcing flat s θ) s := by
  rw [flat_forcing hs]
  refine ((pole_deriv hs).const_mul (-(1:ℝ)/8)).congr_deriv ?_
  ring

theorem flat_match {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (θ : ℝ) :
    correction flat (fun _ => r) (fun _ => seed r) s θ = rayCorrection s := by
  have hpos (t : ℝ) (ht : t ∈ Icc r s) : 0 < t := hr.trans_le ht.1
  have hc : ContinuousOn seed (Icc r s) :=
    fun t ht => (seed_deriv (hpos t ht) θ).continuousAt.continuousWithinAt
  have hct : ContinuousOn (fun t => forcing flat t θ) (Icc r s) := by
    have h₀ : ContinuousOn (fun t : ℝ => (1/8:ℝ)*(t⁻¹)^2) (Icc r s) :=
      continuousOn_const.mul ((continuousOn_id.inv₀ (fun t ht => (hpos t ht).ne')).pow 2)
    exact h₀.congr (fun t ht => flat_forcing (hpos t ht) θ)
  have hi : IntervalIntegrable (fun t => forcing flat t θ) volume r s := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hrs]
  have he : (∫ t in r..s, forcing flat t θ) = seed s - seed r :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hrs hc
      (fun t ht => seed_deriv (hpos t (Ioo_subset_Icc_self ht)) θ) hi
  change rayWeight s * (seed r + (∫ t in r..s, forcing flat t θ)) = rayCorrection s
  rw [he,rayCorrection]
  unfold seed
  ring

def residualConstant (c J G : ℝ) := G + (J/c)*G + (1/c^2)*G + (J/c^3)*G

/-- The coefficient G controls the actual derivatives of the constructed
correction. The inverse-power losses in the Jacobi lower bound are
retained; the argument is only uniform on the stated regular region. -/
theorem lap_bound {j b : Field} {s θ c J G : ℝ}
    (hc : 0 < c) (hj : c ≤ j s θ)
    (hr : |radial j s θ| ≤ J) (ht : |angular j s θ| ≤ J)
    (h₁ : |radial b s θ| ≤ G) (h₂ : |angular b s θ| ≤ G)
    (h₃ : |radial (radial b) s θ| ≤ G) (h₄ : |angular (angular b) s θ| ≤ G) :
    |lap j b s θ| ≤ residualConstant c J G := by
  have hp := hc.trans_le hj
  have hG := (abs_nonneg _).trans h₁
  have hJ := (abs_nonneg _).trans hr
  have hja : |jac j s θ| ≤ J/c := by
    rw [jac,abs_div,abs_of_pos hp]
    exact div_le_div₀ hJ hr hc hj
  have hsq : |invSq j s θ| ≤ 1 / c^2 := by
    rw [invSq,abs_div,abs_one,abs_of_pos (by positivity : 0 < j s θ ^ 2)]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hc.le hj 2)
  have hdr : |drift j s θ| ≤ J/c^3 := by
    rw [drift,abs_neg,abs_div,abs_of_pos (by positivity : 0 < j s θ ^ 3)]
    exact div_le_div₀ hJ ht (by positivity) (pow_le_pow_left₀ hc.le hj 3)
  unfold lap residualConstant
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (abs_add_le _ _).trans (add_le_add h₃ ?_)
      rw [abs_mul]
      exact mul_le_mul hja h₁ (abs_nonneg _) (by positivity)
    · rw [abs_mul]
      exact mul_le_mul hsq h₄ (abs_nonneg _) (by positivity)
  · rw [abs_mul]
    exact mul_le_mul hdr h₂ (abs_nonneg _) (by positivity)

theorem uniform_transport {j : Field} {s θ : ℝ} {start : ℝ → ℝ} (initial : ℝ → ℝ)
    {c J G : ℝ} (hc : 0 < c) (hj : c ≤ j s θ)
    (hd : DifferentiableAt ℝ (fun t => j t θ) s)
    (hi : IntervalIntegrable (fun t => forcing j t θ) volume (start θ) s)
    (hm : StronglyMeasurableAtFilter (fun t => forcing j t θ) (𝓝 s) volume)
    (hf : ContinuousAt (fun t => forcing j t θ) s)
    (ha : Regular (leading j) s θ) (hb : Regular (correction j start initial) s θ)
    (hr : |radial j s θ| ≤ J) (ht : |angular j s θ| ≤ J)
    (h₁ : |radial (correction j start initial) s θ| ≤ G)
    (h₂ : |angular (correction j start initial) s θ| ≤ G)
    (h₃ : |radial (radial (correction j start initial)) s θ| ≤ G)
    (h₄ : |angular (angular (correction j start initial)) s θ| ≤ G) :
    ∀ k : ℝ, 0 < k →
      ‖helmholtz j k (field k (leading j) (correction j start initial)) s θ‖ ≤
        residualConstant c J G / k := by
  intro k hk
  exact wkb_residual initial (hc.trans_le hj) hd hi hm hf ha hb
    (lap_bound hc hj hr ht h₁ h₂ h₃ h₄) hk

#print axioms seed_deriv
#print axioms flat_match
#print axioms lap_bound
#print axioms uniform_transport
end Helmholtz.Simple.OpticalWKB
end
