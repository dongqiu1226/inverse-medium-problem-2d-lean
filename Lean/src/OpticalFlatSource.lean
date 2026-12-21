import OpticalTransport

/-!
Lemma 5.2. Calibration in a flat polar collar away from the pole.
The leading term here has no constant Hankel prefactor. The sign and
coefficient of the first correction follow from the transport equations.
All identities are local to s>0.
-/
noncomputable section
namespace Helmholtz.Simple.OpticalWKB
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real

def flat : Field := fun s _ => s
def rayWeight (s : ℝ) := (Real.sqrt s)⁻¹
def rayCorrection (s : ℝ) := -(1:ℝ)/8 * s⁻¹ * rayWeight s
def radialField (f : ℝ → ℝ) : Field := fun s _ => f s

theorem flat_jac (s θ : ℝ) : jac flat s θ = s⁻¹ := by
  have h : radial flat s θ = 1 := (hasDerivAt_id' s).deriv
  rw [jac,h,flat,one_div]

theorem pole_deriv {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ => t⁻¹) (-(s⁻¹)^2) s := by
  simpa [div_eq_mul_inv,inv_pow] using! (hasDerivAt_id' s).inv hs.ne'

theorem weight_deriv {s : ℝ} (hs : 0 < s) :
    HasDerivAt rayWeight (-(1/2:ℝ)*s⁻¹*rayWeight s) s := by
  have h := leading_deriv (j := flat) (θ := 0) hs (hasDerivAt_id' s).differentiableAt
  have h₁ : radial flat s 0 = 1 := (hasDerivAt_id' s).deriv
  rw [h₁] at h
  change HasDerivAt rayWeight (-(1 / (2 * Real.sqrt s)) / (Real.sqrt s)^2) s at h
  rw [Real.sq_sqrt hs.le] at h
  convert h using 1
  unfold rayWeight
  ring

theorem correction_deriv {s : ℝ} (hs : 0 < s) :
    HasDerivAt rayCorrection (-(3/2:ℝ)*s⁻¹*rayCorrection s) s := by
  have h := ((pole_deriv hs).const_mul (-(1:ℝ)/8)).mul (weight_deriv hs)
  refine h.congr_deriv ?_
  unfold rayCorrection
  ring

theorem radial_power {f : ℝ → ℝ} {m : ℝ}
    (h : ∀ s : ℝ, 0 < s → HasDerivAt f (-m*s⁻¹*f s) s)
    {s : ℝ} (hs : 0 < s) (θ : ℝ) :
    Regular (radialField f) s θ ∧
    lap flat (radialField f) s θ = m^2*(s⁻¹)^2*f s ∧
    transport flat (radialField f) s θ = (1-2*m)*s⁻¹*f s := by
  have hd := h s hs
  have he : deriv f =ᶠ[𝓝 s] fun t => -m*t⁻¹*f t := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact (h t ht).deriv
  have h₂ : HasDerivAt (deriv f) (m*(m+1)*(s⁻¹)^2*f s) s := by
    apply HasDerivAt.congr_of_eventuallyEq _ he
    refine (((pole_deriv hs).const_mul (-m)).mul hd).congr_deriv ?_
    ring
  have hr : Jet f s := by
    refine ⟨?_,h₂.differentiableAt⟩
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact (h t ht).differentiableAt
  have hc : Jet (fun _ : ℝ => f s) θ := by
    refine ⟨Filter.Eventually.of_forall (fun _ => differentiableAt_const _),?_⟩
    have hc : deriv (fun _ : ℝ => f s) = fun _ => 0 :=
      funext fun t => (hasDerivAt_const t (f s)).deriv
    rw [hc]
    exact differentiableAt_const _
  have h₁ : radial (radialField f) s θ = -m*s⁻¹*f s := hd.deriv
  have h₃ : radial (radial (radialField f)) s θ = m*(m+1)*(s⁻¹)^2*f s := h₂.deriv
  have h₄ : angular (radialField f) s = fun _ => 0 :=
    funext fun t => (hasDerivAt_const t (f s)).deriv
  have h₅ : angular (angular (radialField f)) s θ = 0 := by
    rw [angular,h₄]
    exact (hasDerivAt_const θ (0:ℝ)).deriv
  refine ⟨⟨hr,hc⟩,?_,?_⟩
  · rw [lap,h₃,h₁,h₅,h₄,flat_jac]
    ring
  · rw [transport,h₁,flat_jac,radialField]
    ring

theorem flat_forcing {s : ℝ} (hs : 0 < s) (θ : ℝ) :
    forcing flat s θ = (1/8:ℝ)*(s⁻¹)^2 := by
  have h := (radial_power (f := rayWeight) (m := 1/2) (fun _ h => weight_deriv h) hs θ).2.1
  have hp : 0 < rayWeight s := inv_pos.mpr (Real.sqrt_pos.mpr hs)
  change lap flat (radialField rayWeight) s θ / (2*rayWeight s) = _
  rw [h]
  field_simp
  <;> ring

theorem flat_regular {s : ℝ} (hs : 0 < s) (θ : ℝ) :
    Regular (leading flat) s θ ∧ Regular (radialField rayCorrection) s θ ∧
    transport flat (leading flat) s θ = 0 ∧
    transport flat (radialField rayCorrection) s θ = lap flat (leading flat) s θ ∧
    lap flat (radialField rayCorrection) s θ = -(9/32:ℝ)*(s⁻¹)^3*rayWeight s := by
  obtain ⟨hA,hL,hT⟩ := radial_power (f := rayWeight) (m := 1/2) (fun _ h => weight_deriv h) hs θ
  obtain ⟨hB,hL',hT'⟩ := radial_power (f := rayCorrection) (m := 3/2) (fun _ h => correction_deriv h) hs θ
  have he : leading flat = radialField rayWeight := rfl
  rw [he,hT,hT',hL,hL']
  refine ⟨hA,hB,?_,?_,?_⟩ <;> simp [rayCorrection] <;> ring

theorem flat_error {k s : ℝ} (hk : 0 < k) (hs : 0 < s) (θ : ℝ) :
    ‖helmholtz flat k (field k (leading flat) (radialField rayCorrection)) s θ‖ =
      (9/32:ℝ)*(s⁻¹)^3*rayWeight s / k := by
  obtain ⟨ha,hb,h₀,h₁,h₂⟩ := flat_regular hs θ
  rw [exact_error ha hb h₀ h₁ hk.ne',h₂,abs_of_pos hk]
  have hw : 0 < rayWeight s := inv_pos.mpr (Real.sqrt_pos.mpr hs)
  rw [neg_mul,neg_mul,abs_neg,abs_of_pos (by positivity)]

#print axioms flat_jac
#print axioms pole_deriv
#print axioms weight_deriv
#print axioms correction_deriv
#print axioms radial_power
#print axioms flat_forcing
#print axioms flat_regular
#print axioms flat_error
end Helmholtz.Simple.OpticalWKB
end
