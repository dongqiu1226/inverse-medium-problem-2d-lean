import NicholsonOrder

/-!
Lemma 2.3. Unnormalized Lebesgue measure on one full turn. This file
treats both signs of the angular index; all sums here are finite until
the L² convergence argument. A physical arclength norm carries in
addition the radius of its circle.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology ComplexConjugate
namespace Helmholtz.Radial.Circle

def ν : Measure ℝ := volume.restrict (Ioc 0 (2*π))
abbrev CircleL2 := Lp ℂ 2 ν

def phase (j : ℤ) (t : ℝ) : ℂ := Complex.exp ((j : ℂ) * t * Complex.I)

theorem phase_cont (j : ℤ) : Continuous (phase j) := by unfold phase; fun_prop

theorem phase_norm (j : ℤ) (t : ℝ) : ‖phase j t‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

theorem phase_mem (j : ℤ) : MemLp (phase j) 2 ν := by
  have h : Integrable (fun t => ‖phase j t‖ ^ 2) ν := by
    change IntegrableOn _ (Ioc 0 (2*π))
    exact (((phase_cont j).norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_Icc (a := (0 : ℝ)) (b := 2*π))).mono_set Ioc_subset_Icc_self
  exact (memLp_two_iff_integrable_sq_norm (phase_cont j).aestronglyMeasurable).mpr h

def mode (j : ℤ) : CircleL2 := (phase_mem j).toLp (phase j)

theorem mode_ae (j : ℤ) : ∀ᵐ t ∂ν, mode j t = phase j t := (phase_mem j).coeFn_toLp

theorem phase_cancel (i j : ℤ) (t : ℝ) :
    phase j t * conj (phase i t) = phase (j-i) t := by
  unfold phase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast, Int.cast_sub]
  ring

theorem phase_integral_zero {j : ℤ} (hj : j ≠ 0) : (∫ t, phase j t ∂ν) = 0 := by
  let b : ℂ := (j : ℂ) * Complex.I
  have hd (t : ℝ) : HasDerivAt (phase j) (b * phase j t) t := by
    have hz := ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (j : ℂ)).mul_const Complex.I
    unfold phase
    convert hz.cexp using 1 <;> simp [b] <;> ring
  have he : phase j (2*π) = 1 := by
    unfold phase
    convert Complex.exp_int_mul_two_pi_mul_I j using 2 <;> push_cast <;> ring
  have hi : IntervalIntegrable (fun t => b * phase j t) volume 0 (2*π) :=
    (continuous_const.mul (phase_cont j)).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by positivity),
    he, show phase j 0 = 1 by simp [phase], sub_self] at h
  have hb : b ≠ 0 := mul_ne_zero (by exact_mod_cast hj) Complex.I_ne_zero
  exact (mul_eq_zero.mp h).resolve_left hb

theorem phase_integral_same : (∫ t, phase 0 t ∂ν) = ((2*π : ℝ) : ℂ) := by
  unfold ν
  rw [← intervalIntegral.integral_of_le (by positivity)]
  simp [phase, intervalIntegral.integral_const, Complex.real_smul]

theorem mode_pair (i j : ℤ) : inner ℂ (mode i) (mode j) =
    if i = j then ((2*π : ℝ) : ℂ) else 0 := by
  rw [L2.inner_def]
  have he : (∫ t, inner ℂ (mode i t) (mode j t) ∂ν) = ∫ t, phase (j-i) t ∂ν := by
    apply integral_congr_ae
    filter_upwards [mode_ae i, mode_ae j] with t hi hj
    rw [hi, hj, RCLike.inner_apply', mul_comm, phase_cancel]
  rw [he]
  by_cases hij : i = j
  · rw [if_pos hij, hij, sub_self, phase_integral_same]
  · rw [if_neg hij, phase_integral_zero (sub_ne_zero.mpr (Ne.symm hij))]

def partialSum (s : Finset ℤ) (c : ℤ → ℂ) : CircleL2 := ∑ j ∈ s, c j • mode j

theorem extract {s : Finset ℤ} (c : ℤ → ℂ) {j : ℤ} (hj : j ∈ s) :
    inner ℂ (mode j) (partialSum s c) = c j * ((2*π : ℝ) : ℂ) := by
  rw [partialSum, inner_sum, Finset.sum_eq_single_of_mem j hj]
  · rw [inner_smul_right, mode_pair, if_pos rfl]
  · intro i _ hi
    rw [inner_smul_right, mode_pair, if_neg (Ne.symm hi), mul_zero]

theorem pair_left (s : Finset ℤ) (c : ℤ → ℂ) (u : CircleL2) :
    inner ℂ (partialSum s c) u = ∑ j ∈ s, conj (c j) * inner ℂ (mode j) u := by
  rw [partialSum, sum_inner]
  simp only [inner_smul_left]

theorem finite_energy (s : Finset ℤ) (c : ℤ → ℂ) :
    ‖partialSum s c‖ ^ 2 = (2*π) * ∑ j ∈ s, ‖c j‖ ^ 2 := by
  apply Complex.ofReal_injective
  have h : inner ℂ (partialSum s c) (partialSum s c) =
      (((2*π) * ∑ j ∈ s, ‖c j‖ ^ 2 : ℝ) : ℂ) := by
    rw [pair_left, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [extract c hj]
    have hc : conj (c j) * c j = ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
      rw [← RCLike.inner_apply', inner_self_eq_norm_sq_to_K]
      simp
    rw [← mul_assoc, hc, mul_comm]
  simpa [inner_self_eq_norm_sq_to_K] using h

def coefficient (u : CircleL2) (j : ℤ) : ℂ := inner ℂ (mode j) u / ((2*π : ℝ) : ℂ)

/-- The inner trace need not admit any pointwise Fourier expansion. -/
theorem projection_le (s : Finset ℤ) (u : CircleL2) :
    ‖partialSum s (coefficient u)‖ ≤ ‖u‖ := by
  let p := partialSum s (coefficient u)
  have hz : ((2*π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2*π : ℝ) ≠ 0)
  have he : inner ℂ p p = inner ℂ p u := by
    change inner ℂ (partialSum s (coefficient u)) (partialSum s (coefficient u)) =
      inner ℂ (partialSum s (coefficient u)) u
    rw [pair_left, pair_left]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [extract (coefficient u) hj]
    simp only [coefficient, div_mul_cancel₀ _ hz]
  have h : ‖p‖ ^ 2 ≤ ‖p‖ * ‖u‖ := by
    have ht := norm_inner_le_norm p u (𝕜 := ℂ)
    rw [← he] at ht
    simpa [inner_self_eq_norm_sq_to_K, norm_pow] using ht
  change ‖p‖ ≤ _
  nlinarith [norm_nonneg p, norm_nonneg u]

/-- C. An estimate on any finite set of signed modes. -/
theorem sum_bound (s : Finset ℤ) (u : CircleL2) (c : ℤ → ℂ)
    {D : ℝ} (hD : 0 ≤ D) (h : ∀ j ∈ s, ‖c j‖ ≤ D * ‖coefficient u j‖) :
    ‖partialSum s c‖ ≤ D * ‖u‖ := by
  have hsq : ‖partialSum s c‖ ^ 2 ≤ (D * ‖partialSum s (coefficient u)‖) ^ 2 := by
    rw [mul_pow, finite_energy, finite_energy, mul_left_comm (D^2) (2*π)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h i hi) _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (projection_le s u) hD)
  exact le_of_sq_le_sq hsq (by positivity)

/-- A physical trace identification in L² suffices to pass the bound
through the limit. No hypothesis on pointwise convergence is required. -/
theorem limit_bound (u v : CircleL2) (c : ℤ → ℂ)
    (S : ℕ → Finset ℤ) (hv : Tendsto (fun n => partialSum (S n) c) atTop (𝓝 v))
    {D : ℝ} (hD : 0 ≤ D) (h : ∀ n, ∀ j ∈ S n, ‖c j‖ ≤ D * ‖coefficient u j‖) :
    ‖v‖ ≤ D * ‖u‖ :=
  le_of_tendsto hv.norm (Eventually.of_forall fun n => sum_bound (S n) u c hD (h n))

#print axioms phase_cont
#print axioms phase_norm
#print axioms phase_mem
#print axioms mode_ae
#print axioms phase_cancel
#print axioms phase_integral_zero
#print axioms phase_integral_same
#print axioms mode_pair
#print axioms extract
#print axioms pair_left
#print axioms finite_energy
#print axioms projection_le
#print axioms sum_bound
#print axioms limit_bound

end Helmholtz.Radial.Circle
end
