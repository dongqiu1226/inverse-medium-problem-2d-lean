import OpticalPolarHelmholtz

/-!
Lemma 5.2. Construct both amplitudes on a regular segment of a polar
ray by integrating the transport equation. The lower endpoint and the
integration constant may vary with angle when the segment is matched to
a free-space solution. Matching at the point source is still required.
-/
noncomputable section
namespace Helmholtz.Simple.OpticalWKB
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real

def leading (j : Field) (s θ : ℝ) := (Real.sqrt (j s θ))⁻¹

def forcing (j : Field) (s θ : ℝ) := lap j (leading j) s θ / (2 * leading j s θ)

def primitive (j : Field) (start initial : ℝ → ℝ) (s θ : ℝ) :=
  initial θ + ∫ t in start θ..s, forcing j t θ

def correction (j : Field) (start initial : ℝ → ℝ) (s θ : ℝ) :=
  leading j s θ * primitive j start initial s θ

theorem leading_pos {j : Field} {s θ : ℝ} (hp : 0 < j s θ) :
    0 < leading j s θ := inv_pos.mpr (Real.sqrt_pos.mpr hp)

theorem leading_deriv {j : Field} {s θ : ℝ} (hp : 0 < j s θ)
    (hd : DifferentiableAt ℝ (fun t => j t θ) s) :
    HasDerivAt (fun t => leading j t θ)
      (-(radial j s θ / (2 * Real.sqrt (j s θ))) / (Real.sqrt (j s θ))^2) s := by
  have h := (hd.hasDerivAt.sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne'
  simpa only [neg_div,leading,radial] using! h

theorem leading_transport {j : Field} {s θ : ℝ} (hp : 0 < j s θ)
    (hd : DifferentiableAt ℝ (fun t => j t θ) s) :
    transport j (leading j) s θ = 0 := by
  have he : radial (leading j) s θ =
      -(radial j s θ / (2 * Real.sqrt (j s θ))) / (Real.sqrt (j s θ))^2 :=
    (leading_deriv hp hd).deriv
  rw [transport,he,Real.sq_sqrt hp.le,jac,leading]
  field_simp [hp.ne',(Real.sqrt_pos.mpr hp).ne']
  <;> ring

theorem primitive_deriv {j : Field} {s θ : ℝ} {start : ℝ → ℝ} (initial : ℝ → ℝ)
    (hi : IntervalIntegrable (fun t => forcing j t θ) volume (start θ) s)
    (hm : StronglyMeasurableAtFilter (fun t => forcing j t θ) (𝓝 s) volume)
    (hc : ContinuousAt (fun t => forcing j t θ) s) :
    HasDerivAt (fun t => primitive j start initial t θ) (forcing j s θ) s :=
  (intervalIntegral.integral_hasDerivAt_right hi hm hc).const_add (initial θ)

theorem corrected_transport {j : Field} {s θ : ℝ} {start : ℝ → ℝ} (initial : ℝ → ℝ)
    (hp : 0 < j s θ) (hd : DifferentiableAt ℝ (fun t => j t θ) s)
    (hi : IntervalIntegrable (fun t => forcing j t θ) volume (start θ) s)
    (hm : StronglyMeasurableAtFilter (fun t => forcing j t θ) (𝓝 s) volume)
    (hc : ContinuousAt (fun t => forcing j t θ) s) :
    transport j (correction j start initial) s θ = lap j (leading j) s θ := by
  have ha := leading_deriv hp hd
  have hb := primitive_deriv initial hi hm hc
  have hs : radial (correction j start initial) s θ =
      radial (leading j) s θ * primitive j start initial s θ +
      leading j s θ * forcing j s θ := by
    unfold radial
    rw [ha.deriv]
    exact (ha.mul hb).deriv
  have ht := leading_transport hp hd
  have hf : (2 * leading j s θ) * forcing j s θ = lap j (leading j) s θ :=
    mul_div_cancel₀ _ (mul_pos (by norm_num) (leading_pos hp)).ne'
  rw [transport,hs,correction]
  unfold transport at ht
  linear_combination primitive j start initial s θ * ht + hf

/-- The residual estimate follows from the constructed coefficients.
Its uniformity uses a bound on the residual coefficient before k is fixed. -/
theorem wkb_residual {j : Field} {s θ : ℝ} {start : ℝ → ℝ} (initial : ℝ → ℝ)
    (hp : 0 < j s θ) (hd : DifferentiableAt ℝ (fun t => j t θ) s)
    (hi : IntervalIntegrable (fun t => forcing j t θ) volume (start θ) s)
    (hm : StronglyMeasurableAtFilter (fun t => forcing j t θ) (𝓝 s) volume)
    (hc : ContinuousAt (fun t => forcing j t θ) s)
    (ha : Regular (leading j) s θ) (hb : Regular (correction j start initial) s θ)
    {C : ℝ} (hC : |lap j (correction j start initial) s θ| ≤ C)
    {k : ℝ} (hk : 0 < k) :
    ‖helmholtz j k (field k (leading j) (correction j start initial)) s θ‖ ≤ C/k := by
  rw [exact_error ha hb (leading_transport hp hd)
    (corrected_transport initial hp hd hi hm hc) hk.ne',abs_of_pos hk]
  exact div_le_div_of_nonneg_right hC hk.le

#print axioms leading_pos
#print axioms leading_deriv
#print axioms leading_transport
#print axioms primitive_deriv
#print axioms corrected_transport
#print axioms wkb_residual
end Helmholtz.Simple.OpticalWKB
end
