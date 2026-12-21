import ScMedia

/-!
Lemma 4.3. Manuscript lines 899–945. Normalizations and exact
pointwise subtraction of two half-time integrals. Negative times
include the endpoint 0, a Lebesgue null set. Stone's classical
formula is used as a separate jump identity. The propagation
residual does not enter that identity.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff


abbrev Kernel := ℝ → Plane → Plane → ℂ

def timeIntegrand (h : ℝ) («ω» : ℝ → ℝ) (W : Kernel) (E : ℝ) (x y : Plane) (t : ℝ) :=
  Complex.exp (((t*E/h:ℝ):ℂ)*Complex.I) * («ω» t : ℂ) * W t x y

def timeKernel (h : ℝ) («ω» : ℝ → ℝ) (W : Kernel) (E : ℝ) (x y : Plane) :=
  ((2*Real.pi*h:ℝ):ℂ)⁻¹ * ∫ t,
    Complex.exp (((t*E/h:ℝ):ℂ)*Complex.I) * («ω» t : ℂ) * W t x y

def upperTime (h : ℝ) («ω» : ℝ → ℝ) (W : Kernel) (E : ℝ) (x y : Plane) :=
  (Complex.I / (h:ℂ)) * ∫ t in Ioi (0:ℝ), timeIntegrand h «ω» W E x y t

def lowerTime (h : ℝ) («ω» : ℝ → ℝ) (W : Kernel) (E : ℝ) (x y : Plane) :=
  -(Complex.I / (h:ℂ)) * ∫ t in Iic (0:ℝ), timeIntegrand h «ω» W E x y t

def jumpFactor := (2 * (Real.pi : ℂ) * Complex.I)⁻¹

theorem jump_bound : ‖jumpFactor‖ ≤ 1 := by
  unfold jumpFactor
  rw [norm_inv,norm_mul,norm_mul,Complex.norm_I,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos Real.pi_pos,Complex.norm_two,mul_one]
  exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])

theorem time_integrable {«ω» : ℝ → ℝ} (hω : Continuous «ω») (hw : HasCompactSupport «ω»)
    {W : Kernel} (h E : ℝ) (x y : Plane) (hc : Continuous (fun t => W t x y)) :
    Integrable (timeIntegrand h «ω» W E x y) := by
  have ht : Continuous (timeIntegrand h «ω» W E x y) := by
    unfold timeIntegrand
    fun_prop
  apply ht.integrable_of_hasCompactSupport
  exact (show IsCompact (tsupport «ω») from hw).of_isClosed_subset
    isClosed_closure (closure_mono (by
      intro t ht
      change timeIntegrand h «ω» W E x y t ≠ 0 at ht
      change «ω» t ≠ 0
      exact fun he => ht (by simp [timeIntegrand,he])))

theorem half_times {h : ℝ} (hh : 0 < h) {«ω» : ℝ → ℝ}
    {W : Kernel} {E : ℝ} {x y : Plane} (hi : Integrable (timeIntegrand h «ω» W E x y)) :
    jumpFactor * (upperTime h «ω» W E x y - lowerTime h «ω» W E x y) =
      timeKernel h «ω» W E x y := by
  have he := integral_add_compl (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi hi
  rw [compl_Ioi] at he
  change jumpFactor * (upperTime h «ω» W E x y - lowerTime h «ω» W E x y) =
    ((2*Real.pi*h:ℝ):ℂ)⁻¹ * ∫ t, timeIntegrand h «ω» W E x y t
  rw [← he,upperTime,lowerTime,jumpFactor]
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hf : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  push_cast
  field_simp [Complex.I_ne_zero]
  ring


theorem time_difference {h : ℝ} (hh : 0 < h) {«ω» χ : ℝ → ℝ}
    {W S : Kernel} {E : ℝ} {x y : Plane}
    (hi : Integrable (timeIntegrand h «ω» W E x y))
    {A B : ℂ} (stone : (χ E : ℂ) * S E x y = jumpFactor * (A-B)) :
    (χ E : ℂ) * S E x y - timeKernel h «ω» W E x y =
      jumpFactor * ((A - upperTime h «ω» W E x y) - (B - lowerTime h «ω» W E x y)) := by
  rw [stone,← half_times hh hi]
  ring

theorem time_difference_bound {h : ℝ} (hh : 0 < h) {«ω» χ : ℝ → ℝ}
    {W S : Kernel} {E : ℝ} {x y : Plane}
    (hi : Integrable (timeIntegrand h «ω» W E x y))
    {A B : ℂ} {C M : ℝ} (stone : (χ E : ℂ) * S E x y = jumpFactor * (A-B))
    (hu : ‖A - upperTime h «ω» W E x y‖ ≤ C*h^M)
    (hl : ‖B - lowerTime h «ω» W E x y‖ ≤ C*h^M) :
    ‖(χ E : ℂ) * S E x y - timeKernel h «ω» W E x y‖ ≤ 2*C*h^M := by
  rw [time_difference hh hi stone,norm_mul]
  exact ((mul_le_of_le_one_left (norm_nonneg _) jump_bound).trans
    ((norm_sub_le _ _).trans (add_le_add hu hl))).trans_eq (by ring)

/-- The jump in the unweighted Helmholtz equation is i/2 times
the normalized angular row integral. In the conjugated space the
row already includes both square-root weights. -/
theorem normalized_jump {h : ℝ} (hh : 0 < h) (row : ℂ) :
    jumpFactor * (((h:ℂ)^2)⁻¹ * (Complex.I/2) * row) =
      ((4*Real.pi*h^2:ℝ):ℂ)⁻¹ * row := by
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hf : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  unfold jumpFactor
  push_cast
  field_simp [Complex.I_ne_zero]
  ring

#print axioms jump_bound
#print axioms time_integrable
#print axioms half_times
#print axioms time_difference
#print axioms time_difference_bound
#print axioms normalized_jump

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
