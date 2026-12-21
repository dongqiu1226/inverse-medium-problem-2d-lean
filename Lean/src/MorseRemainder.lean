import MorseFresnel

/-!
Lemma 5.6. Classification C. Two finite-interval integrations for real
amplitudes. Endpoint terms remain explicit even when the amplitude vanishes
near both ends. No stationary-phase expansion is assumed.
-/
noncomputable section
namespace Helmholtz.Simple.FiniteMorse
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff

def central (κ x y : ℝ) : ℂ :=
  rate κ ^ 2 * (x : ℂ) - rate κ * ((y/2 : ℝ) : ℂ)

def main (κ a b : ℝ) (f g h j : ℝ → ℝ) : ℂ :=
  central κ (f 0) (h 0) * fresnel κ a b +
    rate κ * edge κ a b (op 0 g) - edge κ a b (op 0 (op 2 j))

/-- The first correction is in quadrature. Its real cross term vanishes
exactly for a real amplitude at either sign of the quadratic phase. -/
theorem central_energy (κ x y : ℝ) :
    ‖central κ x y‖^2 = κ^4*x^2 + κ^2*y^2/4 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [central,rate,pow_two,Complex.mul_re,Complex.mul_im]
  <;> ring

/-- The last integral is the only error and involves four ordinary
derivatives through two explicitly weighted averages. -/
theorem two_parts {a b R : ℝ} (hab : a ≤ b) (hs : Icc a b ⊆ zone R)
    (κ : ℝ) {f g h j k : ℝ → ℝ}
    (hf : ∀ x ∈ zone R, HasDerivAt f (g x) x)
    (hg : ∀ x ∈ zone R, HasDerivAt g (h x) x)
    (hh : ∀ x ∈ zone R, HasDerivAt h (j x) x)
    (hj : ∀ x ∈ zone R, HasDerivAt j (k x) x)
    (hk : ContinuousOn k (zone R)) :
    rate κ ^ 2 * osc κ a b f = main κ a b f g h j +
      osc κ a b (op 1 (op 3 k)) := by
  have cf : ContinuousOn f (zone R) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have cg : ContinuousOn g (zone R) := fun x hx => (hg x hx).continuousAt.continuousWithinAt
  have ch : ContinuousOn h (zone R) := fun x hx => (hh x hx).continuousAt.continuousWithinAt
  have cj : ContinuousOn j (zone R) := fun x hx => (hj x hx).continuousAt.continuousWithinAt
  have h₁ := quadratic_parts hab hs κ cf (op_cont 1 ch)
    (fun x hx => op_diff 0 hg ch hx) (fun x hx => op_split hf cg hx)
  have hA : ∀ x ∈ zone R, HasDerivAt (op 1 h) (op 2 j x) x :=
    fun _ hx => op_diff 1 hh cj hx
  have hB : ∀ x ∈ zone R, HasDerivAt (op 2 j) (op 3 k x) x :=
    fun _ hx => op_diff 2 hj hk hx
  have h₂ := quadratic_parts hab hs κ (op_cont 1 ch) (op_cont 1 (op_cont 3 hk))
    (fun x hx => op_diff 0 hB (op_cont 3 hk) hx)
    (fun x hx => op_split hA (op_cont 2 cj) hx)
  rw [op_one_center] at h₂
  unfold main central
  linear_combination rate κ * h₁ - h₂

/-- Uniform in the amplitude family whenever the fourth derivative
bound, interval and sign-independent lower frequency bound are uniform.
The displayed factor |κ|⁻² is valid for every nonzero frequency. -/
theorem two_term_bound {a b R M : ℝ} (hab : a ≤ b) (hs : Icc a b ⊆ zone R)
    {κ : ℝ} (hκ : κ ≠ 0) {f g h j k : ℝ → ℝ}
    (hf : ∀ x ∈ zone R, HasDerivAt f (g x) x)
    (hg : ∀ x ∈ zone R, HasDerivAt g (h x) x)
    (hh : ∀ x ∈ zone R, HasDerivAt h (j x) x)
    (hj : ∀ x ∈ zone R, HasDerivAt j (k x) x)
    (hk : ContinuousOn k (zone R)) (hM : ∀ x ∈ zone R, |k x| ≤ M) :
    ‖osc κ a b f - main κ a b f g h j / rate κ ^ 2‖ ≤ (b-a)*M/|κ|^2 := by
  have hu : ∀ x ∈ zone R, |op 3 k x| ≤ M := fun _ hx => op_bound 3 hk hM hx
  have hv : ∀ x ∈ zone R, |op 1 (op 3 k) x| ≤ M :=
    fun _ hx => op_bound 1 (op_cont 3 hk) hu hx
  have hd := uniform_osc_bound hab hs κ (op_cont 1 (op_cont 3 hk)) hv
  have hr : ‖rate κ‖ = |κ| := by simp [rate,norm_mul,Real.norm_eq_abs]
  have hr₀ : rate κ ≠ 0 := norm_ne_zero_iff.mp (by rw [hr]; exact abs_ne_zero.mpr hκ)
  have hcancel : rate κ ^ 2 * (main κ a b f g h j / rate κ ^ 2) = main κ a b f g h j := by
    field_simp
  rw [le_div_iff₀ (sq_pos_of_ne_zero (abs_ne_zero.mpr hκ)),mul_comm _ (|κ|^2),
    ← hr,← norm_pow,← norm_mul,mul_sub,hcancel,
    two_parts hab hs κ hf hg hh hj hk,add_sub_cancel_left]
  exact hd

#print axioms central_energy
#print axioms two_parts
#print axioms two_term_bound
end Helmholtz.Simple.FiniteMorse
end
