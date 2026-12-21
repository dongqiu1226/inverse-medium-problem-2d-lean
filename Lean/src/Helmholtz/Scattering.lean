import Mathlib

/-!
Non-propagation parts of §§2 and 4, source/main.tex.  All analytic
inputs not deduced here are ordinary hypotheses of the statements.
We use complex Hilbert spaces, the actual operator norm and the
normalized Fourier basis of the circle.  Bessel estimates are separate.
-/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped InnerProduct ENNReal

namespace Helmholtz.Scattering

/-! L436–492. Localization and construction of the measure are not
implicit in these results. The commutator has already been tested. -/

/-- A local defect measure cannot have positive weighted mass, if its
transport identity and the two sign conditions of L473–480 hold. -/
theorem defect_exclusion {X : Type*} [MeasurableSpace X] (γ : Measure X)
    (χ m b Hχ Hb : X → ℝ) {A c : ℝ} (hc : 0 < c)
    (hm : Integrable (fun z => χ z * m z) γ)
    (ha : Integrable (fun z => χ z * Hb z + (b z - A) * Hχ z) γ)
    (hs : ∀ᵐ z ∂γ, 0 ≤ χ z ∧ (χ z ≠ 0 → 4 * m z * c ≤ Hb z) ∧
      (Hχ z ≠ 0 → b z ≤ A ∧ Hχ z ≤ 0))
    (transport : (∫ z, χ z * Hb z + (b z - A) * Hχ z ∂γ) = 0) :
    (∫ z, χ z * m z ∂γ) ≤ 0 := by
  have h := integral_mono_ae (hm.const_mul (4 * c)) ha (by
    filter_upwards [hs] with z hz
    have hterm : 0 ≤ (b z - A) * Hχ z := by
      by_cases h : Hχ z = 0
      · simp [h]
      · obtain ⟨hb, hχ⟩ := hz.2.2 h
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hb) hχ
    change 4 * c * (χ z * m z) ≤ χ z * Hb z + (b z - A) * Hχ z
    by_cases h : χ z = 0
    · simpa only [h, zero_mul, mul_zero, zero_add] using hterm
    · linarith [mul_le_mul_of_nonneg_left (hz.2.1 h) hz.1])
  rw [integral_const_mul, transport] at h
  by_contra! hpos
  exact (mul_pos (show 0 < 4 * c by positivity) hpos).not_ge h

/-- Factorization of a jump in a noncommutative algebra. Q = k²(m−1).
The hypotheses are the two resolvent identities, for retarded and
advanced resolvents respectively. No inverse of a compact cutoff is used. -/
theorem resolvent_jump {𝒜 : Type*} [Ring 𝒜] (R A R₀ A₀ Q : 𝒜)
    (outgoing : (1 + R * Q) * R₀ = R)
    (incoming : A₀ * (1 + Q * A) = A) :
    (1 + R * Q) * (R₀ - A₀) * (1 + Q * A) = R - A := by
  rw [mul_sub, sub_mul, outgoing, mul_assoc (1 + R * Q) A₀ _, incoming]
  noncomm_ring

/-- L495–497. A second resolvent identity in a module, before applying
the outgoing far-field functional. The frequency square belongs to Qᵢ. -/
theorem total_field_difference {𝒜 X : Type*} [Ring 𝒜] [AddCommGroup X] [Module 𝒜 X]
    (R R₀ Q₁ Q₂ : 𝒜) (u₁ u₂ incident : X)
    (hR : (1 + R * Q₁) * R₀ = R)
    (h₁ : u₁ = (1 + R * Q₁) • incident)
    (h₂ : u₂ = incident + R₀ • (Q₂ • u₂)) :
    u₁ - u₂ = R • ((Q₁ - Q₂) • u₂) := by
  have h := congrArg (fun T : 𝒜 => T • (Q₂ • u₂)) hR
  change ((1 + R * Q₁) * R₀) • (Q₂ • u₂) = R • (Q₂ • u₂) at h
  have hx : (1 + R * Q₁) • u₂ = u₁ + R • (Q₂ • u₂) := by
    calc
      _ = (1 + R * Q₁) • (incident + R₀ • (Q₂ • u₂)) :=
        congrArg (fun x => (1 + R * Q₁) • x) h₂
      _ = _ := by rw [smul_add, ← mul_smul, h, h₁]
  rw [add_smul, one_smul, mul_smul] at hx
  rw [sub_smul, smul_sub]
  rw [add_comm u₂] at hx
  exact sub_eq_sub_iff_add_eq_add.mpr hx.symm

section Operators
variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- L484–492. Operator version of V V* = 4 Im R, with the exact factor 2
in ‖V‖ ≤ 2 √(C/k).  Symmetric spatial localization of R is understood. -/
theorem synthesis_bound (R : X →L[ℂ] X) (V : Y →L[ℂ] X) {k C : ℝ}
    (jump : V ∘L V† = (-2 * Complex.I) • (R - R†))
    (cut : ‖R‖ ≤ C / k) :
    ‖V‖ ≤ 2 * Real.sqrt (C / k) := by
  have hc := (norm_nonneg R).trans cut
  have hv : ‖V‖ ^ 2 ≤ 4 * (C / k) := by
    calc
      _ = ‖V ∘L V†‖ := by
        simpa only [adjoint_adjoint, LinearIsometryEquiv.norm_map, sq] using
          (norm_adjoint_comp_self (V†)).symm
      _ = 2 * ‖R - R†‖ := by rw [jump, norm_smul, norm_mul]; norm_num
      _ ≤ 2 * (‖R‖ + ‖R†‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
      _ ≤ _ := by rw [LinearIsometryEquiv.norm_map]; linarith
  apply (sq_le_sq₀ (norm_nonneg V) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt hc]
  linarith

/-- L1083–1098.  Here B is χM_B and s = 4πh.  The hypothesis on the
diagonal is obtained separately from short time and negligible return. -/
theorem gram_diagonal (B : X →L[ℂ] Y) (T : X →L[ℂ] X) {s D : ℝ}
    (hs : 0 ≤ s) (hD : 0 ≤ D)
    (gram : B† ∘L B = (s : ℂ) ^ 2 • T)
    (bound : ‖T‖ ≤ D ^ 2) :
    ‖B‖ ≤ s * D := by
  apply (sq_le_sq₀ (norm_nonneg B) (mul_nonneg hs hD)).mp
  rw [sq ‖B‖, ← norm_adjoint_comp_self B, gram, norm_smul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs, mul_pow]
  exact mul_le_mul_of_nonneg_left bound (sq_nonneg _)

/-- L1099–1100.  Two different diagonal bounds may be used. The first
conclusion is the full operator and the second also accounts for T⁰. -/
theorem gram_cross (B C : X →L[ℂ] Y) (T T₀ : X →L[ℂ] X) {s D F : ℝ}
    (hs : 0 < s)
    (gram : B† ∘L C = (s : ℂ) ^ 2 • T)
    (hB : ‖B‖ ≤ s * D) (hC : ‖C‖ ≤ s * F) :
    ‖T‖ ≤ D * F ∧ ‖T‖ + ‖T - T₀‖ ≤ 2 * D * F + ‖T₀‖ := by
  have h : ‖T‖ ≤ D * F := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hs)
    calc
      s ^ 2 * ‖T‖ = ‖B† ∘L C‖ := by
        rw [gram, norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
      _ ≤ ‖B†‖ * ‖C‖ := opNorm_comp_le _ _
      _ ≤ s * D * (s * F) := by
        rw [LinearIsometryEquiv.norm_map]
        exact mul_le_mul hB hC (norm_nonneg _) ((norm_nonneg _).trans hB)
      _ = s ^ 2 * (D * F) := by ring
  exact ⟨h, by linarith [norm_sub_le T T₀]⟩

/-- L1123–1126, L1197–1199. The two input terms live in the same data
space Y, with the final negligible contribution taken in X. The scalar
κ is 4π.  The test bound follows with constants independent of h. -/
theorem measured_test (B : X →L[ℂ] Y) (raw err : Y) (y rem : X)
    {κ h D d N : ℝ} (hκ : 0 < κ) (hh : 0 < h)
    (hB : ‖B‖ ≤ (κ * h) * D)
    (test : ((κ * h : ℝ) : ℂ) ^ 2 • (y - rem) = (B†) (raw + err))
    (hraw : ‖raw‖ ≤ h * Real.sqrt h * d)
    (herr : ‖err‖ ≤ h * Real.sqrt h * N)
    (hrem : ‖rem‖ ≤ Real.sqrt h * N) :
    ‖y‖ ≤ Real.sqrt h * (D / κ * (d + N) + N) := by
  have h₀ : ‖y - rem‖ ≤ Real.sqrt h * (D / κ * (d + N)) := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos (mul_pos hκ hh))
    calc
      (κ * h) ^ 2 * ‖y - rem‖ = ‖(B†) (raw + err)‖ := by
        rw [← test, norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (mul_pos hκ hh)]
      _ ≤ ‖B†‖ * ‖raw + err‖ := (B†).le_opNorm _
      _ ≤ κ * h * D * (h * Real.sqrt h * d + h * Real.sqrt h * N) := by
        rw [LinearIsometryEquiv.norm_map]
        exact mul_le_mul hB ((norm_add_le _ _).trans (add_le_add hraw herr))
          (norm_nonneg _) ((norm_nonneg _).trans hB)
      _ = (κ * h) ^ 2 * (Real.sqrt h * (D / κ * (d + N))) := by
        field_simp
        <;> ring
  have hy : ‖y‖ ≤ ‖y - rem‖ + ‖rem‖ := by
    simpa only [sub_add_cancel] using norm_add_le (y - rem) rem
  rw [mul_add]
  exact hy.trans (add_le_add h₀ hrem)

end Operators



section Uniform
variable {I X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- L447–453. i encodes the medium and the wave number. For every fixed
frequency window there is an estimate with an uncontrolled constant.
If a uniform estimate fails, the normalized outputs have unit norm and
the semiclassical residual divided by h is at most 1/(n+1).
Here g = k⁻² f and h = k⁻¹. -/
theorem failed_cutoff_sequence (k : I → ℝ) (R : I → X →L[ℂ] X)
    (hk : ∀ i, 0 < k i)
    (window : ∀ K : ℝ, ∃ D : ℝ, ∀ i, k i ≤ K → ‖R i‖ ≤ D / k i)
    (failure : ¬ ∃ C : ℝ, 0 < C ∧ ∀ i, ‖R i‖ ≤ C / k i) :
    ∃ (i : ℕ → I) (f : ℕ → X), ∀ n : ℕ, (n : ℝ) < k (i n) ∧
      ‖R (i n) (f n)‖ = 1 ∧ ‖f n‖ / k (i n) < 1 / (n + 1 : ℝ) := by
  have one (n : ℕ) : ∃ (i : I) (f : X), (n : ℝ) < k i ∧
      ‖R i f‖ = 1 ∧ ‖f‖ / k i < 1 / (n + 1 : ℝ) := by
    obtain ⟨D, hD⟩ := window n
    let C := max D ((n : ℝ) + 1)
    have hC : (n : ℝ) + 1 ≤ C := le_max_right _ _
    have hCp : 0 < C := lt_of_lt_of_le (by positivity) hC
    have hbad : ¬ ∀ i, ‖R i‖ ≤ C / k i := fun h => failure ⟨C, hCp, h⟩
    obtain ⟨i, hbadᵢ⟩ := not_forall.mp hbad
    have hki := hk i
    have hlarge : (n : ℝ) < k i := by
      by_contra! hle
      exact hbadᵢ ((hD i hle).trans (div_le_div_of_nonneg_right (le_max_left _ _) hki.le))
    have badVec : ¬ ∀ x, ‖R i x‖ ≤ C / k i * ‖x‖ :=
      fun h => hbadᵢ ((R i).opNorm_le_bound (by positivity) h)
    obtain ⟨x, hx⟩ := not_forall.mp badVec
    have hx' := lt_of_not_ge hx
    have hp : 0 < ‖R i x‖ := lt_of_le_of_lt (by positivity) hx'
    let a : ℂ := ((‖R i x‖ : ℝ) : ℂ)⁻¹
    have ha : ‖a‖ = ‖R i x‖⁻¹ := by
      unfold a
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
    refine ⟨i, a • x, hlarge, ?_, ?_⟩
    · rw [map_smul, norm_smul, ha, inv_mul_cancel₀ hp.ne']
    · rw [norm_smul, ha]
      have he : ((n : ℝ) + 1) * ‖x‖ < ‖R i x‖ * k i := by
        apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hC (norm_nonneg x))
        rwa [div_mul_eq_mul_div, div_lt_iff₀ hki] at hx'
      field_simp
      <;> linarith
  choose i f h using one
  exact ⟨i, f, h⟩

/-- The only phase-space input used by the uniform estimate below.
The extraction, tightness, outgoing support condition and commutator
calculation at L454–476 are not asserted to be proved here. -/
structure TransportTest (P : Type*) [MeasurableSpace P] where
  γ : Measure P
  χ : P → ℝ
  m : P → ℝ
  b : P → ℝ
  Hχ : P → ℝ
  Hb : P → ℝ
  A : ℝ
  c : ℝ
  hc : 0 < c
  mass_int : Integrable (fun z => χ z * m z) γ
  test_int : Integrable (fun z => χ z * Hb z + (b z - A) * Hχ z) γ
  signs : ∀ᵐ z ∂γ, 0 ≤ χ z ∧ (χ z ≠ 0 → 4 * m z * c ≤ Hb z) ∧
    (Hχ z ≠ 0 → b z ≤ A ∧ Hχ z ≤ 0)
  transport : (∫ z, χ z * Hb z + (b z - A) * Hχ z ∂γ) = 0

/-- L436–492. Conditional uniform form, with the same constant across
the entire family I. The weak-limit extraction is an explicit premise. -/
theorem direct_of_transport {P : Type*} [MeasurableSpace P] (k : I → ℝ)
    (R : I → X →L[ℂ] X) (V : I → Y →L[ℂ] X) (hk : ∀ i, 0 < k i)
    (window : ∀ K : ℝ, ∃ D : ℝ, ∀ i, k i ≤ K → ‖R i‖ ≤ D / k i)
    (extract : ∀ (i : ℕ → I) (f : ℕ → X),
      (∀ n : ℕ, (n : ℝ) < k (i n) ∧ ‖R (i n) (f n)‖ = 1 ∧
        ‖f n‖ / k (i n) < 1 / (n + 1 : ℝ)) →
      ∃ w : TransportTest P, 0 < ∫ z, w.χ z * w.m z ∂w.γ)
    (jump : ∀ i, V i ∘L (V i)† = (-2 * Complex.I) • (R i - (R i)†)) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, ‖R i‖ ≤ C / k i ∧
      ‖V i‖ ≤ 2 * Real.sqrt (C / k i) := by
  have existsC : ∃ C : ℝ, 0 < C ∧ ∀ i, ‖R i‖ ≤ C / k i := by
    by_contra h
    obtain ⟨i, f, hf⟩ := failed_cutoff_sequence k R hk window h
    obtain ⟨w, hw⟩ := extract i f hf
    exact hw.not_ge (defect_exclusion w.γ w.χ w.m w.b w.Hχ w.Hb
      w.hc w.mass_int w.test_int w.signs w.transport)
  obtain ⟨C, hp, hC⟩ := existsC
  exact ⟨C, hp, fun i => ⟨hC i, synthesis_bound (R i) (V i) (jump i) (hC i)⟩⟩

/-- L484–490. The full jump follows from the free jump, one outgoing
resolvent equation, self-adjointness of the real potential and the
Lippmann–Schwinger formula. No adjoint equation is a separate input. -/
theorem perturbed_jump (R R₀ Q : X →L[ℂ] X) (V V₀ : Y →L[ℂ] X)
    (outgoing : (1 + R * Q) * R₀ = R) (realPotential : Q† = Q)
    (waves : V = (1 + R * Q) ∘L V₀)
    (free : V₀ ∘L V₀† = (-2 * Complex.I) • (R₀ - R₀†)) :
    V ∘L V† = (-2 * Complex.I) • (R - R†) := by
  have adj : (1 + R * Q)† = 1 + Q * R† := by
    rw [map_add, ContinuousLinearMap.adjoint_one, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.adjoint_comp, realPotential, ContinuousLinearMap.mul_def]
  have incoming : R₀† * (1 + Q * R†) = R† := by
    have he : ((1 + R * Q) * R₀)† = R† := congrArg (fun T : X →L[ℂ] X => T†) outgoing
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp, adj] at he
    exact he
  rw [waves, ContinuousLinearMap.adjoint_comp, adj, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc V₀, free, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul]
  change (-2 * Complex.I) • ((1 + R * Q) * ((R₀ - R₀†) * (1 + Q * R†))) = _
  rw [← mul_assoc (1 + R * Q), resolvent_jump R (R†) R₀ (R₀†) Q outgoing incoming]

/-- L436–492. Uniform estimate at the physical normalization k^{-1/2}.
The index i ranges over pairs (m,k) with k ≥ k₀. -/
theorem direct {P : Type*} [MeasurableSpace P] {k₀ : ℝ} (hk₀ : 0 < k₀)
    (k : I → ℝ) (R R₀ Q : I → X →L[ℂ] X) (V V₀ : I → Y →L[ℂ] X)
    (hk : ∀ i, k₀ ≤ k i)
    (window : ∀ K : ℝ, ∃ D : ℝ, ∀ i, k i ≤ K → ‖R i‖ ≤ D / k i)
    (extract : ∀ (i : ℕ → I) (f : ℕ → X),
      (∀ n : ℕ, (n : ℝ) < k (i n) ∧ ‖R (i n) (f n)‖ = 1 ∧
        ‖f n‖ / k (i n) < 1 / (n + 1 : ℝ)) →
      ∃ w : TransportTest P, 0 < ∫ z, w.χ z * w.m z ∂w.γ)
    (outgoing : ∀ i, (1 + R i * Q i) * R₀ i = R i)
    (realPotential : ∀ i, (Q i)† = Q i)
    (waves : ∀ i, V i = (1 + R i * Q i) ∘L V₀ i)
    (free : ∀ i, V₀ i ∘L (V₀ i)† = (-2 * Complex.I) • (R₀ i - (R₀ i)†)) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, ‖R i‖ ≤ C / k i ∧ ‖V i‖ ≤ C / Real.sqrt (k i) := by
  obtain ⟨C, hC, est⟩ := direct_of_transport k R V (fun i => hk₀.trans_le (hk i))
    window extract (fun i => perturbed_jump (R i) (R₀ i) (Q i) (V i) (V₀ i)
      (outgoing i) (realPotential i) (waves i) (free i))
  refine ⟨max C (2 * Real.sqrt C), hC.trans_le (le_max_left _ _), ?_⟩
  intro i
  have hp := hk₀.trans_le (hk i)
  refine ⟨(est i).1.trans (div_le_div_of_nonneg_right (le_max_left _ _) hp.le),
    (est i).2.trans ?_⟩
  rw [Real.sqrt_div hC.le, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)

#print axioms perturbed_jump
#print axioms direct

end Uniform

/-! L532–547. Parseval on the normalized circle, followed by integration
over incident directions. The original and far-field radii are fixed. -/

section Comparison

open AddCircle
open scoped Topology

variable {T : ℝ} [hT : Fact (0 < T)]

/-- No asymptotic information is used in comparing orders, only
Nicholson's integral and positivity of its kernel. The function K
stands for t ↦ K₀(2k sinh t) at the fixed wave number. -/
theorem nicholson_lower (H : ℤ → ℂ) (K : ℝ → ℝ)
    (hK : ∀ t : ℝ, 0 < t → 0 ≤ K t)
    (hi : ∀ j : ℤ, IntegrableOn (fun t => Real.cosh (2 * j * t) * K t) (Ioi 0))
    (identity : ∀ j : ℤ, ‖H j‖ ^ 2 =
      (8 / Real.pi ^ 2) * ∫ t in Ioi (0 : ℝ), Real.cosh (2 * j * t) * K t)
    (j : ℤ) : ‖H 0‖ ^ 2 ≤ ‖H j‖ ^ 2 := by
  rw [identity, identity]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply setIntegral_mono_on (hi 0) (hi j) measurableSet_Ioi
  intro t ht
  exact mul_le_mul_of_nonneg_right (by simpa using
    (Real.one_le_cosh (2 * (j : ℝ) * t))) (hK t ht)

/-- L543. In particular the zero mode cannot vanish. Positive kernel
on the open half-line suffices, including a singularity at zero. -/
theorem nicholson_positive (H : ℤ → ℂ) (K : ℝ → ℝ)
    (hK : ∀ t : ℝ, 0 < t → 0 < K t)
    (hi : ∀ j : ℤ, IntegrableOn (fun t => Real.cosh (2 * j * t) * K t) (Ioi 0))
    (identity : ∀ j : ℤ, ‖H j‖ ^ 2 =
      (8 / Real.pi ^ 2) * ∫ t in Ioi (0 : ℝ), Real.cosh (2 * j * t) * K t)
    (j : ℤ) : 0 < ‖H j‖ ^ 2 := by
  let f : ℝ → ℝ := fun t => Real.cosh (2 * j * t) * K t
  have hf (t : ℝ) (ht : 0 < t) : 0 < f t := mul_pos (Real.cosh_pos _) (hK t ht)
  have hs : Ioi (0 : ℝ) ⊆ Function.support f ∩ Ioi 0 :=
    fun t ht => ⟨(hf t ht).ne', ht⟩
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hf t ht).le
  rw [identity]
  refine mul_pos (by positivity) ((setIntegral_pos_iff_support_of_nonneg_ae hn (hi j)).mpr ?_)
  exact lt_of_lt_of_le (by simp [Real.volume_Ioi]) (measure_mono hs)

#print axioms nicholson_positive

/-- L543–546. A positive asymptotic coefficient and a nonvanishing
continuous function on compact subintervals give one uniform bound.
For the paper A(k) = k ‖H₀(k)‖², L = 2/π. -/
theorem uniform_lower {a L : ℝ} (A : ℝ → ℝ) (hL : 0 < L)
    (continuousA : ContinuousOn A (Ici a)) (positiveA : ∀ k, a ≤ k → 0 < A k)
    (asymptotic : Filter.Tendsto A Filter.atTop (𝓝 L)) :
    ∃ c : ℝ, 0 < c ∧ ∀ k, a ≤ k → c ≤ A k := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1
    (asymptotic.eventually (lt_mem_nhds (show L / 2 < L by linarith)))
  obtain ⟨c, hc, hcompact⟩ := (isCompact_Icc (a := a) (b := M)).exists_forall_le'
    (continuousA.mono Icc_subset_Ici_self) (a := 0) (fun k hk => positiveA k hk.1)
  refine ⟨min c (L / 2), lt_min hc (by positivity), fun k hk => ?_⟩
  rcases le_total k M with h | h
  · exact (min_le_left _ _).trans (hcompact k ⟨hk, h⟩)
  · exact (min_le_right _ _).trans (hM k h).le

/-- The modulus squared of the outgoing multiplier is uniformly
bounded by 2/(πc), with no loss as k increases. -/
theorem outgoing_multiplier {k c : ℝ} (hk : 0 < k) (hc : 0 < c)
    (H α : ℂ) (lower : c ≤ k * ‖H‖ ^ 2)
    (modulus : ‖α‖ = Real.sqrt (2 / (Real.pi * k)) / ‖H‖) :
    ‖α‖ ^ 2 ≤ 2 / (Real.pi * c) := by
  rw [modulus, div_pow, Real.sq_sqrt (by positivity), div_div]
  rw [mul_assoc]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (mul_le_mul_of_nonneg_left lower Real.pi_pos.le)

/-- Parseval is invoked here as a proved Mathlib theorem for the full
integer Fourier series. Both sides are genuine circle integrals. -/
theorem parseval_multiplier (f g : Lp ℂ 2 (@haarAddCircle T hT))
    (α : ℤ → ℂ) {B : ℝ} (bound : ∀ j, ‖α j‖ ^ 2 ≤ B)
    (modes : ∀ j, fourierCoeff g j = α j * fourierCoeff f j) :
    (∫ x : AddCircle T, ‖g x‖ ^ 2 ∂haarAddCircle) ≤
      B * ∫ x : AddCircle T, ‖f x‖ ^ 2 ∂haarAddCircle := by
  refine hasSum_le ?_ (hasSum_sq_fourierCoeff g) ((hasSum_sq_fourierCoeff f).mul_left B)
  intro j
  rw [modes, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (bound j) (sq_nonneg _)

/-- L534. Integrate the estimate over the incident direction as well.
The hypotheses on the two data families are integrability of their
squared L² norms. The same result holds for any incident measure. -/
theorem comparison {D : Type*} [MeasurableSpace D] (σ : Measure D)
    (near far : D → Lp ℂ 2 (@haarAddCircle T hT))
    (H α : ℤ → ℂ) {k c : ℝ} (hk : 0 < k) (hc : 0 < c)
    (hzero : c ≤ k * ‖H 0‖ ^ 2)
    (horder : ∀ j, ‖H 0‖ ^ 2 ≤ ‖H j‖ ^ 2)
    (modulus : ∀ j, ‖α j‖ = Real.sqrt (2 / (Real.pi * k)) / ‖H j‖)
    (modes : ∀ d j, fourierCoeff (far d) j = α j * fourierCoeff (near d) j)
    (hi : Integrable (fun d => ∫ x : AddCircle T, ‖near d x‖ ^ 2 ∂haarAddCircle) σ)
    (ho : Integrable (fun d => ∫ x : AddCircle T, ‖far d x‖ ^ 2 ∂haarAddCircle) σ) :
    Real.sqrt (∫ d, (∫ x : AddCircle T, ‖far d x‖ ^ 2 ∂haarAddCircle) ∂σ) ≤
      Real.sqrt (2 / (Real.pi * c)) *
        Real.sqrt (∫ d, (∫ x : AddCircle T, ‖near d x‖ ^ 2 ∂haarAddCircle) ∂σ) := by
  have hb (j : ℤ) : ‖α j‖ ^ 2 ≤ 2 / (Real.pi * c) :=
    outgoing_multiplier hk hc (H j) (α j)
      (hzero.trans (mul_le_mul_of_nonneg_left (horder j) hk.le)) (modulus j)
  rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 / (Real.pi * c)), ← integral_const_mul]
  apply Real.sqrt_le_sqrt
  exact integral_mono ho (hi.const_mul _) fun d =>
    parseval_multiplier (near d) (far d) α hb (modes d)

end Comparison


/-! L555–558.  We separate the scalar lower bound for the derivative
from the repeated integration by parts. The latter uses a finite chain
of periodic primitives, with a bound only on the final amplitude. -/

/-- The constant in the phase gap can be taken as (a−1)/(a+1). -/
theorem phase_gap {k a v j : ℝ} (hk : 0 < k) (ha : 1 < a)
    (hv : |v| ≤ 1) (hj : a * k < |j|) :
    (a - 1) / (a + 1) * (k + |j|) ≤ |k * v - j| := by
  have hv' : |k * v| ≤ k := by
    rw [abs_mul, abs_of_pos hk]
    simpa using mul_le_mul_of_nonneg_left hv hk.le
  have hl : |j| - k ≤ |k * v - j| := by
    rw [abs_sub_comm]
    exact (sub_le_sub_left hv' _).trans (abs_sub_abs_le_abs_sub j (k * v))
  apply le_trans _ hl
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < a + 1)]
  linarith

/-- Normalized angular integral. The factor exp(−ijt) belongs to F. -/
def angularMean (F : ℝ → ℂ) : ℂ :=
  (∫ t in (0 : ℝ)..2 * Real.pi, F t) / ((2 * Real.pi : ℝ) : ℂ)

/-- At stage m write Fₘ = Bₘ' + Fₘ₊₁ / ω. The boundary terms cancel.
In the application Bₘ is the oscillatory function divided by i times
the phase derivative. Uniform symbol bounds are still an input. -/
theorem ibp_mean (F B : ℕ → ℝ → ℂ) (ω : ℝ) (N : ℕ)
    (hi : ∀ m, IntervalIntegrable (F m) volume 0 (2 * Real.pi))
    (hp : ∀ m, B m (2 * Real.pi) = B m 0)
    (hd : ∀ m t, HasDerivAt (B m) (F m t - F (m + 1) t / (ω : ℂ)) t) :
    angularMean (F 0) = angularMean (F N) / (ω : ℂ) ^ N := by
  have step (m : ℕ) : angularMean (F m) = angularMean (F (m + 1)) / (ω : ℂ) := by
    have hnext : IntervalIntegrable (fun t => F (m + 1) t / (ω : ℂ))
        volume 0 (2 * Real.pi) := (hi (m + 1)).div_const _
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hd m t) ((hi m).sub hnext)
    rw [hp, sub_self, intervalIntegral.integral_sub (hi m) hnext,
      intervalIntegral.integral_div] at he
    unfold angularMean
    rw [sub_eq_zero.mp he, div_div, div_div, mul_comm (ω : ℂ)]
  induction N with
  | zero => simp
  | succ n ih =>
    rw [ih, step n, pow_succ, div_div, mul_comm (ω : ℂ)]

/-- With |j|>ak, the angular frequency k+|j| is at least one.
This gives the full real-exponent statement, even though the number of
integrations by parts is a natural number. -/
theorem high_mode (F B : ℕ → ℝ → ℂ) {k a L C : ℝ} {j : ℤ}
    (hk : 0 < k) (ha : 1 < a) (hj : a * k < |(j : ℝ)|)
    (N : ℕ) (hN : L ≤ (N : ℝ))
    (hi : ∀ m, IntervalIntegrable (F m) volume 0 (2 * Real.pi))
    (hp : ∀ m, B m (2 * Real.pi) = B m 0)
    (hd : ∀ m t, HasDerivAt (B m)
      (F m t - F (m + 1) t / ((k + |(j : ℝ)| : ℝ) : ℂ)) t)
    (hC : ∀ t : ℝ, ‖F N t‖ ≤ C) :
    ‖angularMean (F 0)‖ ≤ C * (k + |(j : ℝ)|) ^ (-L) := by
  let ω := k + |(j : ℝ)|
  have hj' : (1 : ℝ) ≤ |(j : ℝ)| := by
    have hne : j ≠ 0 := by
      intro e
      rw [e, Int.cast_zero, abs_zero] at hj
      exact (mul_pos (by linarith : 0 < a) hk).not_ge hj.le
    have hpos : (0 : ℤ) < |j| := abs_pos.mpr hne
    have h : (1 : ℤ) ≤ |j| := by omega
    exact_mod_cast h
  have hω : 1 ≤ ω := by unfold ω; linarith
  have hω₀ : 0 < ω := zero_lt_one.trans_le hω
  have hπ : 0 < 2 * Real.pi := by positivity
  have hbound : ‖angularMean (F N)‖ ≤ C := by
    unfold angularMean
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hπ, div_le_iff₀ hπ]
    simpa only [sub_zero, abs_of_pos hπ] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (f := F N) (a := 0) (b := 2 * Real.pi) (C := C) (fun t _ => hC t))
  change ‖angularMean (F 0)‖ ≤ C * ω ^ (-L)
  rw [ibp_mean F B ω N hi hp hd, norm_div, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hω₀, div_eq_mul_inv, ← Real.rpow_natCast,
    ← Real.rpow_neg hω₀.le]
  exact mul_le_mul hbound (Real.rpow_le_rpow_of_exponent_le hω (neg_le_neg hN))
    (by positivity) ((norm_nonneg _).trans hbound)

/-! L1042–1070. Normalized angular L² row estimates. -/

/-- Conversion between the Hilbert space norm and the energy integral. -/
theorem row_energy {D : Type*} [MeasurableSpace D] {σ : Measure D} (f : Lp ℂ 2 σ) :
    ∫ d, ‖f d‖ ^ 2 ∂σ = ‖f‖ ^ 2 := by
  have h := congr_arg RCLike.re (L2.inner_def (𝕜 := ℂ) f f)
  rw [← integral_re] at h
  · simp only [← norm_sq_eq_re_inner] at h
    exact h.symm
  · exact L2.integrable_inner f f

/-- A finite partition transfers bounds for the diagonal spectral
densities to both the smoothed and original rows. The factor 4πh²
in the density formula cancels the h⁻² growth. The lower bound on m
is absorbed into C, and r is the complementary spectral cutoff. -/
theorem smooth_rows {D J : Type*} [MeasurableSpace D] {σ : Measure D} [Fintype J]
    (u v r : Lp ℂ 2 σ) (pieces : J → Lp ℂ 2 σ) (S : J → ℝ)
    {h C A B : ℝ} (hh : 0 < h) (hsmall : h ≤ 1)
    (hC : 0 ≤ C) (hB : 0 ≤ B)
    (density : ∀ j, ‖pieces j‖ ^ 2 = 4 * Real.pi * h ^ 2 * S j)
    (diag : ∀ j, S j ≤ C / h ^ 2)
    (parts : v = (∑ j, pieces j) + r)
    (rest : ‖r‖ ≤ A) (perturb : ‖u - v‖ ≤ B * h ^ (7 / 16 : ℝ)) :
    let bound := (Fintype.card J : ℝ) * Real.sqrt (4 * Real.pi * C) + A + B
    (∫ d, ‖v d‖ ^ 2 ∂σ) ≤ bound ^ 2 ∧ (∫ d, ‖u d‖ ^ 2 ∂σ) ≤ bound ^ 2 := by
  have piece (j : J) : ‖pieces j‖ ≤ Real.sqrt (4 * Real.pi * C) := by
    apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
    rw [density]
    apply le_trans (mul_le_mul_of_nonneg_left (diag j) (by positivity :
      0 ≤ 4 * Real.pi * h ^ 2))
    apply le_of_eq
    field_simp
    <;> ring
  have hv : ‖v‖ ≤ (Fintype.card J : ℝ) * Real.sqrt (4 * Real.pi * C) + A := by
    rw [parts]
    apply (norm_add_le _ _).trans
    refine add_le_add ((norm_sum_le _ _).trans ?_) rest
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun j _ => piece j))
  have hu : ‖u‖ ≤ ‖v‖ + B := by
    have hd := perturb.trans (mul_le_of_le_one_right hB
      (Real.rpow_le_one hh.le hsmall (by norm_num)))
    have he := norm_add_le v (u - v)
    rw [add_comm v, sub_add_cancel] at he
    exact he.trans (add_le_add le_rfl hd)
  dsimp only
  rw [row_energy, row_energy]
  exact ⟨pow_le_pow_left₀ (norm_nonneg _) (hv.trans (le_add_of_nonneg_right hB)) 2,
    pow_le_pow_left₀ (norm_nonneg _) (hu.trans (add_le_add hv le_rfl)) 2⟩

/-- L1068, L1135–1144, L1159. All inequalities go in the direction
for 0<h≤1. This includes the tighter margin 1/80 in the C¹,¹ branch. -/
theorem smoothing_scales {h : ℝ} (hh : 0 < h) (hsmall : h ≤ 1) :
    let ρ : ℝ := 39 / 40
    let μ : ℝ := 5 * ρ / 2 - 2
    μ = 7 / 16 ∧
    h ^ (2 * ρ) * h ^ (1 / 2 : ℝ) ≤ h ^ (2 + μ) ∧
    h ^ (1 + μ) * h ^ (1 / 8 : ℝ) ≤ h ^ (3 / 2 : ℝ) ∧
    h ^ (1 + 2 * μ) ≤ h ^ (3 / 2 : ℝ) ∧
    h ^ (1 + μ) * h ^ (1 / 4 : ℝ) ≤ h ^ (3 / 2 : ℝ) ∧
    h ^ (2 + μ) ≤ h ^ (3 / 2 : ℝ) := by
  dsimp only
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try rw [← Real.rpow_add hh]
    exact Real.rpow_le_rpow_of_exponent_ge hh hsmall (by norm_num)

/-- L1129. The eighth power form of the L²–L∞ interpolation estimate. -/
theorem field_interpolation {D : Type*} [MeasurableSpace D] {σ : Measure D}
    (f : D → ℂ) {h A B : ℝ} (hA : 0 ≤ A)
    (hi : Integrable (fun x => ‖f x‖ ^ 2) σ)
    (hbound : ∀ᵐ x ∂σ, ‖f x‖ ≤ A) (h₂ : (∫ x, ‖f x‖ ^ 2 ∂σ) ≤ B * h) :
    (∫ x, ‖f x‖ ^ 8 ∂σ) ≤ A ^ 6 * (B * h) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left h₂ (pow_nonneg hA 6))
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg ?_ (hi.const_mul _) ?_
  · filter_upwards with x
    exact pow_nonneg (norm_nonneg _) _
  · filter_upwards [hbound] with x hx
    change ‖f x‖ ^ 8 ≤ A ^ 6 * ‖f x‖ ^ 2
    rw [show 8 = (6 + 2 : ℕ) by decide, pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx 6) (sq_nonneg _)



/-- L1125. Change variables E=h²k² in the squared measured norm. Here
G(E) is the squared HS norm in the original medium, e₂(k)=e_v(k)².
The integration weights and lower band edge are explicit. -/
theorem change_energy {a b h : ℝ} (ha : 0 < a) (hab : a ≤ b) (hh : 0 < h)
    (G e₂ : ℝ → ℝ) (hG : Continuous G) (he : Continuous e₂)
    (hn : ∀ E, 0 ≤ G E)
    (defe : ∀ k ∈ Icc (a / h) (b / h), e₂ k = k ^ 3 * G (h ^ 2 * k ^ 2)) :
    (∫ E in a ^ 2..b ^ 2, G E) ≤
      (2 * h ^ 3 / a ^ 2) * (h * ∫ k in a / h..b / h, e₂ k) := by
  let φ := fun k : ℝ => h ^ 2 * k ^ 2
  let ψ := fun k : ℝ => h ^ 2 * (2 * k)
  have hd (k : ℝ) : HasDerivAt φ (ψ k) k := by
    simpa [φ, ψ] using (hasDerivAt_pow 2 k).const_mul (h ^ 2)
  have hψ : Continuous ψ := by unfold ψ; fun_prop
  have hφ : Continuous φ := by unfold φ; fun_prop
  have eq := intervalIntegral.integral_comp_mul_deriv (a := a/h) (b := b/h)
    (fun k _ => hd k) hψ.continuousOn hG
  have ends (s : ℝ) : φ (s/h) = s ^ 2 := by
    unfold φ
    field_simp
    <;> ring
  rw [ends, ends] at eq
  rw [← eq, ← mul_assoc, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (div_le_div_of_nonneg_right hab hh.le)
    (((hG.comp hφ).mul hψ).intervalIntegrable _ _)
    ((continuous_const.mul he).intervalIntegrable _ _) ?_
  intro k hk
  have hlo := (div_le_iff₀ hh).mp hk.1
  have hk₀ := (div_pos ha hh).le.trans hk.1
  have hsq := pow_le_pow_left₀ ha.le hlo 2
  rw [defe k hk]
  change G (h ^ 2 * k ^ 2) * (h ^ 2 * (2 * k)) ≤ _
  have g := hn (h ^ 2 * k ^ 2)
  have hx := mul_le_mul_of_nonneg_left hsq (show
    0 ≤ 2 * h ^ 2 * k * G (h ^ 2 * k ^ 2) by positivity)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos ha)]
  linarith only [hx]

section Combined
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- L1086–1094. Both small-support diagonal estimates, including the
long-time errors, imply the Gram and cross estimates in a single step.
All cutoffs B,C below already include multiplication by χ. -/
theorem gram {h D F : ℝ} (hh : 0 < h)
    (B C : X →L[ℂ] Y) (TBB TCC TBC T₀ : X →L[ℂ] X)
    (diagB : B† ∘L B = ((4 * Real.pi * h : ℝ) : ℂ) ^ 2 • TBB)
    (diagC : C† ∘L C = ((4 * Real.pi * h : ℝ) : ℂ) ^ 2 • TCC)
    (cross : B† ∘L C = ((4 * Real.pi * h : ℝ) : ℂ) ^ 2 • TBC)
    (hB : ‖TBB‖ ≤ D) (hC : ‖TCC‖ ≤ F) :
    ‖B‖ ≤ (4 * Real.pi * h) * Real.sqrt D ∧
    ‖TBC‖ + ‖TBC - T₀‖ ≤ 2 * Real.sqrt D * Real.sqrt F + ‖T₀‖ := by
  have hs : 0 < 4 * Real.pi * h := by positivity
  have hb := gram_diagonal B TBB hs.le (Real.sqrt_nonneg D) diagB
    (by rw [Real.sq_sqrt ((norm_nonneg _).trans hB)]; exact hB)
  have hc := gram_diagonal C TCC hs.le (Real.sqrt_nonneg F) diagC
    (by rw [Real.sq_sqrt ((norm_nonneg _).trans hC)]; exact hC)
  exact ⟨hb, (gram_cross B C TBC T₀ hs cross hb hc).2⟩

/-- L1111–1119, L1197–1199. Conditional tested estimate for an actual
operator T and vector f. All errors that still require propagation
are separated from the pre-adjoint HS error. -/
theorem measured {h D A d N : ℝ} (hh : 0 < h) (hA : 0 ≤ A)
    (hd : 0 ≤ d) (hN : 0 ≤ N)
    (B : X →L[ℂ] Y) (TBB T : X →L[ℂ] X) (f rem : X) (raw err : Y)
    (diag : B† ∘L B = ((4 * Real.pi * h : ℝ) : ℂ) ^ 2 • TBB)
    (hB : ‖TBB‖ ≤ D)
    (test : ((4 * Real.pi * h : ℝ) : ℂ) ^ 2 • (T f - rem) = (B†) (raw + err))
    (hraw : ‖raw‖ ≤ h * Real.sqrt h * (A * d))
    (herr : ‖err‖ ≤ h * Real.sqrt h * (A * N))
    (hrem : ‖rem‖ ≤ Real.sqrt h * (A * N)) :
    ‖T f‖ ≤ (Real.sqrt D / (4 * Real.pi) + 1) * A * Real.sqrt h * (d + N) := by
  have hs : 0 < 4 * Real.pi * h := by positivity
  have hb := gram_diagonal B TBB hs.le (Real.sqrt_nonneg D) diag
    (by rw [Real.sq_sqrt ((norm_nonneg _).trans hB)]; exact hB)
  have estimate := measured_test B raw err (T f) rem
    (by positivity : 0 < 4 * Real.pi) hh hb test hraw herr hrem
  refine estimate.trans ?_
  linarith only [mul_nonneg (Real.sqrt_nonneg h) (mul_nonneg hA hd)]

end Combined


/-- The actual angular coefficient of √k G₁(z,b exp(it);k).
Here we identify ℝ² with ℂ. -/
def greenMode (G : ℂ → ℂ → ℝ → ℂ) (b k : ℝ) (z : ℂ) (j : ℤ) : ℂ :=
  angularMean (fun t => (Real.sqrt k : ℂ) *
    G z ((b : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) k *
    Complex.exp (-((j : ℂ) * t) * Complex.I))

/-- L533–536. Both assertions of Lemma 2.3, including the dependence
of constants. The functions e and e₁ are the norms of the two measured
differences, not the scattered fields themselves. -/
def ComparisonGoal (k₀ : ℝ) (e e₁ : ℝ → ℝ) (G : ℂ → ℂ → ℝ → ℂ) : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ k, k₀ ≤ k → e k ≤ C * e₁ k) ∧
  ∀ a b : ℝ, 1 < a → a < b → ∀ L : ℝ, 0 < L →
    ∃ C : ℝ, 0 < C ∧ ∀ k, k₀ ≤ k → ∀ z : ℂ, ‖z‖ ≤ 1 →
    ∀ j : ℤ, a * k < |(j : ℝ)| →
      ‖greenMode G b k z j‖ ≤ C * (k + |(j : ℝ)|) ^ (-L)

/-- The full statement follows from mode transfer and the tail
construction. The uniform bounds on the differentiated Hankel
amplitudes in the hypothesis chain remain to be established. -/
theorem comparison_from_modes {D : Type*} [MeasurableSpace D] (σ : Measure D)
    {T : ℝ} [hT : Fact (0 < T)] {k₀ : ℝ} (hk₀ : 0 < k₀)
    (G : ℂ → ℂ → ℝ → ℂ)
    (near far : ℝ → D → Lp ℂ 2 (@AddCircle.haarAddCircle T hT))
    (H α : ℝ → ℤ → ℂ) (K : ℝ → ℝ → ℝ)
    (hK : ∀ k, k₀ ≤ k → ∀ t, 0 < t → 0 < K k t)
    (hint : ∀ k, k₀ ≤ k → ∀ j : ℤ,
      IntegrableOn (fun t => Real.cosh (2 * j * t) * K k t) (Ioi 0))
    (nicholson : ∀ k, k₀ ≤ k → ∀ j : ℤ, ‖H k j‖ ^ 2 =
      (8 / Real.pi ^ 2) * ∫ t in Ioi (0 : ℝ), Real.cosh (2 * j * t) * K k t)
    (hcont : ContinuousOn (fun k => k * ‖H k 0‖ ^ 2) (Ici k₀))
    (hasym : Filter.Tendsto (fun k => k * ‖H k 0‖ ^ 2) Filter.atTop
      (nhds (2 / Real.pi)))
    (modulus : ∀ k, k₀ ≤ k → ∀ j,
      ‖α k j‖ = Real.sqrt (2 / (Real.pi * k)) / ‖H k j‖)
    (modes : ∀ k, k₀ ≤ k → ∀ d j, fourierCoeff (far k d) j =
      α k j * fourierCoeff (near k d) j)
    (hi : ∀ k, k₀ ≤ k → Integrable
      (fun d => ∫ x : AddCircle T, ‖near k d x‖ ^ 2 ∂AddCircle.haarAddCircle) σ)
    (ho : ∀ k, k₀ ≤ k → Integrable
      (fun d => ∫ x : AddCircle T, ‖far k d x‖ ^ 2 ∂AddCircle.haarAddCircle) σ)
    (chain : ∀ a b : ℝ, 1 < a → a < b → ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ k, k₀ ≤ k → ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ j : ℤ, a * k < |(j : ℝ)| →
      ∃ F B : ℕ → ℝ → ℂ, greenMode G b k z j = angularMean (F 0) ∧
      (∀ m, IntervalIntegrable (F m) volume 0 (2 * Real.pi)) ∧
      (∀ m, B m (2 * Real.pi) = B m 0) ∧
      (∀ m t, HasDerivAt (B m)
        (F m t - F (m + 1) t / ((k + |(j : ℝ)| : ℝ) : ℂ)) t) ∧
      (∀ t : ℝ, ‖F N t‖ ≤ C)) :
    ComparisonGoal k₀
      (fun k => Real.sqrt (∫ d,
        (∫ x : AddCircle T, ‖far k d x‖ ^ 2 ∂AddCircle.haarAddCircle) ∂σ))
      (fun k => Real.sqrt (∫ d,
        (∫ x : AddCircle T, ‖near k d x‖ ^ 2 ∂AddCircle.haarAddCircle) ∂σ)) G := by
  constructor
  · obtain ⟨c, hc, hl⟩ := uniform_lower (fun k => k * ‖H k 0‖ ^ 2)
      (by positivity : 0 < 2 / Real.pi) hcont (fun k hk =>
        mul_pos (hk₀.trans_le hk)
          (nicholson_positive (H k) (K k) (hK k hk) (hint k hk) (nicholson k hk) 0)) hasym
    refine ⟨Real.sqrt (2 / (Real.pi * c)), by positivity, fun k hk => ?_⟩
    exact comparison σ (near k) (far k) (H k) (α k) (hk₀.trans_le hk) hc (hl k hk)
      (nicholson_lower (H k) (K k) (fun t ht => (hK k hk t ht).le)
        (hint k hk) (nicholson k hk))
      (modulus k hk) (modes k hk) (hi k hk) (ho k hk)
  · intro a b ha hab L _
    obtain ⟨N, hN⟩ := exists_nat_ge L
    obtain ⟨C, hC, hp⟩ := chain a b ha hab N
    refine ⟨C, hC, ?_⟩
    intro k hk z hz j hj
    obtain ⟨F, B, he, hifi, hper, hd, hf⟩ := hp k hk z hz j hj
    rw [he]
    exact high_mode F B (hk₀.trans_le hk) ha hj N hN hifi hper hd hf

section HilbertSchmidt

variable {ι κ X Y Z : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]

/-- Parseval for arbitrary complex Hilbert bases, with a real sum. -/
theorem hilbert_parseval (b : HilbertBasis ι ℂ X) (v : X) :
    HasSum (fun i => ‖inner ℂ (b i) v‖ ^ 2) (‖v‖ ^ 2) := by
  have h : HasSum (fun i => ‖b.repr v i‖ ^ 2) (‖b.repr v‖ ^ 2) := by
    simpa using lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) (b.repr v)
  simpa only [HilbertBasis.repr_apply_apply, LinearIsometryEquiv.norm_map] using h

/-- L1132–1137. The Hilbert–Schmidt energy of the adjoint is unchanged.
The two sums are exchanged only after proving summability on the
product of the indexing sets, including infinite-dimensional spaces. -/
theorem hs_adjoint (b : HilbertBasis ι ℂ X) (c : HilbertBasis κ ℂ Y)
    (A : X →L[ℂ] Y) {E : ℝ} (h : HasSum (fun i => ‖A (b i)‖ ^ 2) E) :
    HasSum (fun j => ‖(A†) (c j)‖ ^ 2) E := by
  let F := fun p : ι × κ => ‖inner ℂ (c p.2) (A (b p.1))‖ ^ 2
  have hr (i : ι) : HasSum (fun j => F (i, j)) (‖A (b i)‖ ^ 2) :=
    hilbert_parseval c (A (b i))
  have hs : Summable F := by
    refine (summable_prod_of_nonneg (f := F) (fun p => sq_nonneg _)).mpr
      ⟨fun i => (hr i).summable, ?_⟩
    have e : (fun i => ∑' j, F (i, j)) = fun i => ‖A (b i)‖ ^ 2 :=
      funext fun i => (hr i).tsum_eq
    rw [e]
    exact h.summable
  have he : (∑' p, F p) = E := by
    rw [hs.tsum_prod]
    exact (tsum_congr fun i => (hr i).tsum_eq).trans h.tsum_eq
  have hf : HasSum F E := he ▸ hs.hasSum
  have ht : HasSum (fun p : κ × ι => F p.swap) E :=
    (Equiv.prodComm κ ι).hasSum_iff.mpr hf
  refine ht.prod_fiberwise ?_
  intro j
  have col := hilbert_parseval b ((A†) (c j))
  simp_rw [adjoint_inner_right] at col
  change HasSum (fun i => ‖inner ℂ (c j) (A (b i))‖ ^ 2) (‖(A†) (c j)‖ ^ 2)
  simp_rw [norm_inner_symm (𝕜 := ℂ) (c j)]
  exact col

/-- Left multiplication by a bounded operator is bounded on the HS class. -/
theorem hs_left (b : HilbertBasis ι ℂ X) (A : X →L[ℂ] Y) (B : Y →L[ℂ] Z)
    {E : ℝ} (h : HasSum (fun i => ‖A (b i)‖ ^ 2) E) :
    ∃ F : ℝ, HasSum (fun i => ‖(B ∘L A) (b i)‖ ^ 2) F ∧ F ≤ ‖B‖ ^ 2 * E := by
  have hpt (i : ι) : ‖(B ∘L A) (b i)‖ ^ 2 ≤ ‖B‖ ^ 2 * ‖A (b i)‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm (A (b i))) 2
  have hu := h.mul_left (‖B‖ ^ 2)
  have hsum : Summable (fun i => ‖(B ∘L A) (b i)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun i => sq_nonneg _) hpt hu.summable
  exact ⟨_, hsum.hasSum, hasSum_le hpt hsum.hasSum hu⟩

/-- The corresponding right ideal estimate, with no interchange of a
bilinear transpose and an adjoint in the underlying field identity. -/
theorem hs_right (b : HilbertBasis ι ℂ X) (c : HilbertBasis κ ℂ Y)
    {τ : Type*} (d : HilbertBasis τ ℂ Z) (A : X →L[ℂ] Y) (B : Y →L[ℂ] Z)
    {E : ℝ} (h : HasSum (fun j => ‖B (c j)‖ ^ 2) E) :
    ∃ F : ℝ, HasSum (fun i => ‖(B ∘L A) (b i)‖ ^ 2) F ∧ F ≤ ‖A‖ ^ 2 * E := by
  obtain ⟨F, hf, hF⟩ := hs_left d (B†) (A†) (hs_adjoint c d B h)
  have hback := hs_adjoint d b (A† ∘L B†) hf
  rw [adjoint_comp, adjoint_adjoint, adjoint_adjoint] at hback
  rw [LinearIsometryEquiv.norm_map] at hF
  exact ⟨F, hback, hF⟩

end HilbertSchmidt

#print axioms hilbert_parseval
#print axioms hs_adjoint
#print axioms hs_left
#print axioms hs_right

/-- L1125 with the actual square-root norm in the data Hilbert space.
No insertion of a factor k or h into the data norm is implicit. -/
theorem raw_bound {Y : Type*} [NormedAddCommGroup Y]
    {a b h d : ℝ} (ha : 0 < a) (hab : a ≤ b) (hh : 0 < h) (hd : 0 ≤ d)
    (raw : Y) (G e₂ : ℝ → ℝ) (hG : Continuous G) (he : Continuous e₂)
    (hn : ∀ E, 0 ≤ G E)
    (defe : ∀ k ∈ Icc (a / h) (b / h), e₂ k = k ^ 3 * G (h ^ 2 * k ^ 2))
    (normG : ‖raw‖ ^ 2 = ∫ E in a ^ 2..b ^ 2, G E)
    (normd : d ^ 2 = h * ∫ k in a / h..b / h, e₂ k) :
    ‖raw‖ ≤ h * Real.sqrt h * (Real.sqrt (2 / a ^ 2) * d) := by
  have heq := change_energy ha hab hh G e₂ hG he hn defe
  rw [← normG, ← normd] at heq
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hh.le, Real.sq_sqrt (by positivity)]
  exact heq.trans_eq (by ring)

/-- L1128–1149, L1198. Adding the individual pre-adjoint terms does
not lose the factor h^(3/2). The four slots can also contain groups of
terms satisfying the same estimate by triangle inequality. -/
theorem replacement_sum {Y : Type*} [NormedAddCommGroup Y]
    {h A N : ℝ} (hh : 0 < h) (hsmall : h ≤ 1) (hA : 0 ≤ A) (hN : 0 ≤ N)
    (x y z w : Y)
    (hx : ‖x‖ ≤ h ^ (1 + 7 / 16 : ℝ) * h ^ (1 / 8 : ℝ) * (A * N))
    (hy : ‖y‖ ≤ h ^ (1 + 2 * (7 / 16) : ℝ) * (A * N))
    (hz : ‖z‖ ≤ h ^ (1 + 7 / 16 : ℝ) * h ^ (1 / 4 : ℝ) * (A * N))
    (hw : ‖w‖ ≤ h ^ (3 / 2 : ℝ) * (A * N)) :
    ‖x + y + z + w‖ ≤ h * Real.sqrt h * (4 * A * N) := by
  have hs := smoothing_scales hh hsmall
  dsimp only at hs
  obtain ⟨e, _, ex, ey, ez, _⟩ := hs
  rw [e] at ex ey ez
  have hp := mul_nonneg hA hN
  have h₁ := hx.trans (mul_le_mul_of_nonneg_right ex hp)
  have h₂ := hy.trans (mul_le_mul_of_nonneg_right ey hp)
  have h₃ := hz.trans (mul_le_mul_of_nonneg_right ez hp)
  have he : h ^ (3 / 2 : ℝ) = h * Real.sqrt h := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hh,
      Real.rpow_one, Real.sqrt_eq_rpow]
  rw [he] at h₁ h₂ h₃ hw
  linarith only [h₁, h₂, h₃, hw, norm_add_le x y, norm_add_le (x + y) z,
    norm_add_le (x + y + z) w]

/-- L1111–1119. Combined conditional implication from the original
band data, four classes of smoothing errors and the separated
propagation remainder. D and A must be uniform in the chosen chart. -/
theorem measured_from_band {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {a b h D A d N : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hh : 0 < h) (hsmall : h ≤ 1)
    (hA : 0 ≤ A) (hd : 0 ≤ d) (hN : 0 ≤ N)
    (B : X →L[ℂ] Y) (TBB T : X →L[ℂ] X) (f rem : X) (raw x y z w : Y)
    (diag : B† ∘L B = ((4 * Real.pi * h : ℝ) : ℂ) ^ 2 • TBB)
    (hB : ‖TBB‖ ≤ D)
    (test : ((4 * Real.pi * h : ℝ) : ℂ) ^ 2 • (T f - rem) =
      (B†) (raw + (x + y + z + w)))
    (G e₂ : ℝ → ℝ) (hG : Continuous G) (he : Continuous e₂)
    (hn : ∀ E, 0 ≤ G E)
    (defe : ∀ k ∈ Icc (a / h) (b / h), e₂ k = k ^ 3 * G (h ^ 2 * k ^ 2))
    (normG : ‖raw‖ ^ 2 = ∫ E in a ^ 2..b ^ 2, G E)
    (normd : d ^ 2 = h * ∫ k in a / h..b / h, e₂ k)
    (hx : ‖x‖ ≤ h ^ (1 + 7 / 16 : ℝ) * h ^ (1 / 8 : ℝ) * (A * N))
    (hy : ‖y‖ ≤ h ^ (1 + 2 * (7 / 16) : ℝ) * (A * N))
    (hz : ‖z‖ ≤ h ^ (1 + 7 / 16 : ℝ) * h ^ (1 / 4 : ℝ) * (A * N))
    (hw : ‖w‖ ≤ h ^ (3 / 2 : ℝ) * (A * N))
    (hrem : ‖rem‖ ≤ Real.sqrt h * (A * N)) :
    ‖T f‖ ≤ (Real.sqrt D / (4 * Real.pi) + 1) *
      (Real.sqrt (2 / a ^ 2) + 4 * A) * Real.sqrt h * (d + N) := by
  have hp : 0 ≤ h * Real.sqrt h := by positivity
  have hr := raw_bound ha hab hh hd raw G e₂ hG he hn defe normG normd
  have hs := replacement_sum hh hsmall hA hN x y z w hx hy hz hw
  have hC : 0 ≤ Real.sqrt (2 / a ^ 2) + 4 * A := by positivity
  refine measured hh hC hd hN B TBB T f rem raw (x + y + z + w) diag hB test ?_ ?_ ?_
  · exact hr.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hd) hp)
  · exact hs.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hN) hp)
  · have hA' : A ≤ Real.sqrt (2 / a ^ 2) + 4 * A := by
      linarith [Real.sqrt_nonneg (2 / a ^ 2)]
    exact hrem.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hA' hN) (Real.sqrt_nonneg _))

#print axioms raw_bound
#print axioms replacement_sum
#print axioms measured_from_band

/-- L1042–1047. Here each i records the observation point, medium and
band parameters. Taking an actual supremum requires a nonempty family. -/
theorem smooth_uniform {I D J : Type*} [MeasurableSpace D] {σ : Measure D}
    [Fintype J] (obs : Set I) (hne : obs.Nonempty)
    (u v r : I → Lp ℂ 2 σ) (pieces : I → J → Lp ℂ 2 σ)
    (S : I → J → ℝ) (h : I → ℝ) {C A B : ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B)
    (small : ∀ i ∈ obs, 0 < h i ∧ h i ≤ 1)
    (density : ∀ i ∈ obs, ∀ j, ‖pieces i j‖ ^ 2 = 4 * Real.pi * h i ^ 2 * S i j)
    (diag : ∀ i ∈ obs, ∀ j, S i j ≤ C / h i ^ 2)
    (parts : ∀ i ∈ obs, v i = (∑ j, pieces i j) + r i)
    (rest : ∀ i ∈ obs, ‖r i‖ ≤ A)
    (perturb : ∀ i ∈ obs, ‖u i - v i‖ ≤ B * h i ^ (7 / 16 : ℝ)) :
    let bound := (Fintype.card J : ℝ) * Real.sqrt (4 * Real.pi * C) + A + B
    sSup ((fun i => ∫ d, ‖v i d‖ ^ 2 ∂σ) '' obs) ≤ bound ^ 2 ∧
    sSup ((fun i => ∫ d, ‖u i d‖ ^ 2 ∂σ) '' obs) ≤ bound ^ 2 := by
  have point (i : I) (hi : i ∈ obs) := smooth_rows (u i) (v i) (r i) (pieces i) (S i)
    (small i hi).1 (small i hi).2 hC hB (density i hi) (diag i hi) (parts i hi)
    (rest i hi) (perturb i hi)
  dsimp only
  constructor
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨i, hi, rfl⟩
    exact (point i hi).1
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨i, hi, rfl⟩
    exact (point i hi).2

namespace MeasuredFamily

open FourierTransform
open scoped Topology

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Phase := Plane × Plane
abbrev Signal := Lp (α := Plane) ℂ 2

/-- Angular-frequency convention of the paper. The L² transform in
Mathlib uses cycles per unit length, hence the factor 2π. -/
def quarterDensity (v : Signal) (η : Plane) : ℝ :=
  (1 + (2 * Real.pi * ‖η‖) ^ 2) ^ (1 / 4 : ℝ) * ‖(𝓕 v) η‖ ^ 2

def quarter (v : Signal) : ℝ := Real.sqrt (∫ η, quarterDensity v η)

/-- M carries the C¹ metric of the chosen family of admissible media,
and Λ indexes pairs of symbols. The angular kernel space is given the
normalized product measure via the factor (2π)⁻² in the definition of
dataDensity, using coordinates in [0,2π)². -/
def angularSquare : Measure (ℝ × ℝ) :=
  volume.restrict (Ico 0 (2 * Real.pi) ×ˢ Ico 0 (2 * Real.pi))

abbrev Kernel := Lp ℂ 2 angularSquare

structure Fields (M Λ : Type*) where
  a : ℝ
  b : ℝ
  ha : 0 < a
  hab : a < b
  smoothed : M → ℝ → Plane → ℝ
  symbol : Λ → Fin 2 → Set Phase
  product : M → M → Signal → ℝ → Kernel
  op : M → M → Λ → ℝ → Signal →L[ℂ] Signal

structure Trial (M Λ : Type*) where
  n₁ : M
  n₂ : M
  h : ℝ
  cutoff : Λ
  v : Signal
  F : Signal

variable {M Λ : Type*} [MetricSpace M]

def dataDensity (o : Fields M Λ) (q : Trial M Λ) (k : ℝ) : ℝ :=
  k ^ 3 * (‖o.product q.n₁ q.n₂ q.v k‖ / (2 * Real.pi)) ^ 2

def dataNorm (o : Fields M Λ) (q : Trial M Λ) : ℝ :=
  Real.sqrt (q.h * ∫ k in Icc (o.a / q.h) (o.b / q.h), dataDensity o q k)

def testOp (o : Fields M Λ) (q : Trial M Λ) : Signal →L[ℂ] Signal :=
  o.op q.n₁ q.n₂ q.cutoff q.h

/-- L1111–1118. Both symbols must be localized. The input v is real
a.e., supported in the prescribed disk, and belongs to H^(1/4).
The weighted input F is constrained by an a.e. equality. -/
structure Allowed (o : Fields M Λ) (n : M) (z : Phase) (r : ℝ) (q : Trial M Λ) : Prop where
  firstClose : dist q.n₁ n < r
  secondClose : dist q.n₂ n < r
  hpos : 0 < q.h
  hsmall : q.h < r
  support : ∀ i, o.symbol q.cutoff i ⊆ Metric.ball z r
  sobolev : Integrable (quarterDensity q.v) volume
  finiteData : IntegrableOn (dataDensity o q) (Icc (o.a / q.h) (o.b / q.h))
  realInput : ∀ᵐ x ∂(volume : Measure Plane), (q.v x).im = 0
  disk : ∀ᵐ x ∂(volume : Measure Plane), 5 / 4 < ‖x‖ → q.v x = 0
  positive : ∀ x, 0 < o.smoothed q.n₁ q.h x ∧ 0 < o.smoothed q.n₂ q.h x
  weighted : ∀ᵐ x ∂(volume : Measure Plane),
    q.F x = q.v x /
      (Real.sqrt (o.smoothed q.n₁ q.h x * o.smoothed q.n₂ q.h x) : ℂ)

def AtPoint (o : Fields M Λ) (n : M) (z : Phase) (r C : ℝ) : Prop :=
  ∀ q, Allowed o n z r q →
    ‖testOp o q q.F‖ ≤ C * Real.sqrt q.h * (dataNorm o q + quarter q.v)

def MeasuredGoal (o : Fields M Λ) (n : M) (K : Set Phase) : Prop :=
  ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ z ∈ K, AtPoint o n z r C

/-- Shrinking and translating a chart does not change the fields. -/
theorem shrink {o : Fields M Λ} {n : M} {z y : Phase} {r s A C : ℝ}
    (h : AtPoint o n z r A) (small : s + dist y z ≤ r) (le : A ≤ C) :
    AtPoint o n y s C := by
  intro q hq
  have sr : s ≤ r := (le_add_of_nonneg_right dist_nonneg).trans small
  have sup : ∀ i, o.symbol q.cutoff i ⊆ Metric.ball z r := by
    intro i p hp
    have near := Metric.mem_ball.mp (hq.support i hp)
    exact Metric.mem_ball.mpr ((dist_triangle p y z).trans_lt
      ((show dist p y + dist y z < s + dist y z by linarith).trans_le small))
  have good : Allowed o n z r q :=
    ⟨hq.firstClose.trans_le sr, hq.secondClose.trans_le sr, hq.hpos,
      hq.hsmall.trans_le sr, sup, hq.sobolev, hq.finiteData, hq.realInput, hq.disk,
      hq.positive, hq.weighted⟩
  refine (h q good).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right le (Real.sqrt_nonneg _))
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- L1118. A finite-cover proof gives a common coefficient radius,
phase radius, h threshold and constant on the compact set. -/
theorem compact_uniform {o : Fields M Λ} {n : M} {K : Set Phase} (hc : IsCompact K)
    (point : ∀ z ∈ K, ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ AtPoint o n z r C) :
    MeasuredGoal o n K := by
  refine hc.induction_on (p := MeasuredGoal o n) ?_ ?_ ?_ ?_
  · exact ⟨1, 1, zero_lt_one, zero_lt_one, fun _ h => by simp at h⟩
  · intro U V hUV hV
    obtain ⟨r, C, hr, hC, h⟩ := hV
    exact ⟨r, C, hr, hC, fun z hz => h z (hUV hz)⟩
  · intro U V hU hV
    obtain ⟨r, A, hr, hA, hu⟩ := hU
    obtain ⟨s, C, hs, hC, hv⟩ := hV
    refine ⟨min r s, max A C, lt_min hr hs, hA.trans_le (le_max_left _ _), ?_⟩
    intro z hz
    rcases hz with h | h
    · exact shrink (hu z h) (by rw [dist_self, add_zero]; exact min_le_left _ _) (le_max_left _ _)
    · exact shrink (hv z h) (by rw [dist_self, add_zero]; exact min_le_right _ _) (le_max_right _ _)
  · intro z hz
    obtain ⟨r, C, hr, hC, hp⟩ := point z hz
    have hhalf : 0 < r / 2 := by positivity
    refine ⟨Metric.ball z (r / 2), mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds z hhalf), r / 2, C, hhalf, hC, ?_⟩
    intro y hy
    exact shrink hp (by linarith [Metric.mem_ball.mp hy]) le_rfl

/-- L1111–1119, L1123–1126 and L1197–1199 combined. The conditional
input is a local Gram representation, its diagonal bound, the two data
space estimates and a propagation remainder. The compactness step is proved
for the same admissible tests used in the final statement. -/
theorem measured_uniform {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (o : Fields M Λ) (n : M) (K : Set Phase) (hc : IsCompact K)
    (hp : ∀ z ∈ K, z.2 ≠ 0)
    (chart : ∀ z : Phase, z.2 ≠ 0 →
      ∃ r A D : ℝ, 0 < r ∧ 0 < A ∧ ∀ q, Allowed o n z r q →
      ∃ (B : Signal →L[ℂ] Y) (TBB : Signal →L[ℂ] Signal) (rem : Signal) (raw err : Y),
        B† ∘L B = ((4 * Real.pi * q.h : ℝ) : ℂ) ^ 2 • TBB ∧ ‖TBB‖ ≤ D ∧
        ((4 * Real.pi * q.h : ℝ) : ℂ) ^ 2 • (testOp o q q.F - rem) = (B†) (raw + err) ∧
        ‖raw‖ ≤ q.h * Real.sqrt q.h * (A * dataNorm o q) ∧
        ‖err‖ ≤ q.h * Real.sqrt q.h * (A * quarter q.v) ∧
        ‖rem‖ ≤ Real.sqrt q.h * (A * quarter q.v)) :
    MeasuredGoal o n K := by
  apply compact_uniform hc
  intro z hz
  obtain ⟨r, A, D, hr, hA, hlocal⟩ := chart z (hp z hz)
  refine ⟨r, (Real.sqrt D / (4 * Real.pi) + 1) * A, hr, by positivity, ?_⟩
  intro q hq
  obtain ⟨B, TBB, rem, raw, err, diag, hB, test, hraw, herr, hrem⟩ := hlocal q hq
  exact measured hq.hpos hA.le (show 0 ≤ dataNorm o q from Real.sqrt_nonneg _)
    (show 0 ≤ quarter q.v from Real.sqrt_nonneg _) B TBB (testOp o q) q.F rem raw err
    diag hB test hraw herr hrem

/-- L964–967, L1087 and L1113. A neighborhood of a positive
momentum can be chosen so that every pair of directions, even at
different base points, satisfies the angular cutoff condition. -/
def direction (z : Phase) : Plane := ‖z.2‖⁻¹ • z.2

def AngleGood (U : Fin 2 → Set Phase) : Prop :=
  ∀ p ∈ U 0, ∀ q ∈ U 1, p.1 = q.1 → 1 ≤ ‖direction p + direction q‖

theorem angular_neighborhood (z : Phase) (hz : z.2 ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ U : Fin 2 → Set Phase,
      (∀ i, U i ⊆ Metric.ball z r) → AngleGood U := by
  have hp : 0 < ‖z.2‖ := norm_pos_iff.mpr hz
  have hu : ‖direction z‖ = 1 := by
    rw [direction, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
      inv_mul_cancel₀ hp.ne']
  have hs : ContinuousAt (fun p : Phase => p.2) z := continuous_snd.continuousAt
  have hc : ContinuousAt direction z := (hs.norm.inv₀ hp.ne').smul hs
  obtain ⟨r, hr, close⟩ := Metric.continuousAt_iff.mp hc (1/2) (by norm_num)
  refine ⟨r, hr, ?_⟩
  intro U hU p hp' q hq _
  have h₁ := close (Metric.mem_ball.mp (hU 0 hp'))
  have h₂ := close (Metric.mem_ball.mp (hU 1 hq))
  rw [dist_comm, dist_eq_norm] at h₁ h₂
  have eq : direction z + direction z =
      (direction p + direction q) + ((direction z - direction p) + (direction z - direction q)) :=
    by abel
  have two : ‖direction z + direction z‖ = 2 := by
    rw [← two_smul ℝ, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have bd := norm_add_le (direction p + direction q)
    ((direction z - direction p) + (direction z - direction q))
  rw [← eq, two] at bd
  linarith [norm_add_le (direction z - direction p) (direction z - direction q)]

/-- L1095–1100. The short and long contributions are estimated
separately on the diagonal. The same argument then bounds the mixed
long-time term without imposing any relation between the two charts. -/
theorem gram_from_pieces {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {h D F L : ℝ} (hh : 0 < h) (U V : Fin 2 → Set Phase)
    (hU : AngleGood U) (hV : AngleGood V)
    (B C : X →L[ℂ] Y) (TBB TCC TBC TBB₀ TCC₀ TBC₀ : X →L[ℂ] X)
    (diagB : B† ∘L B = ((4 * Real.pi * h : ℝ) : ℂ) ^ 2 • TBB)
    (diagC : C† ∘L C = ((4 * Real.pi * h : ℝ) : ℂ) ^ 2 • TCC)
    (cross : B† ∘L C = ((4 * Real.pi * h : ℝ) : ℂ) ^ 2 • TBC)
    (shortB : AngleGood U → ‖TBB₀‖ ≤ D)
    (shortC : AngleGood V → ‖TCC₀‖ ≤ F)
    (shortBC : AngleGood U → ‖TBC₀‖ ≤ L)
    (longB : ‖TBB - TBB₀‖ ≤ 1) (longC : ‖TCC - TCC₀‖ ≤ 1) :
    ‖B‖ ≤ 4 * Real.pi * h * Real.sqrt (1 + D) ∧
      ‖TBC‖ + ‖TBC - TBC₀‖ ≤ 2 * Real.sqrt (1 + D) * Real.sqrt (1 + F) + L := by
  have hB : ‖TBB‖ ≤ 1 + D := by
    have he := norm_add_le (TBB - TBB₀) TBB₀
    rw [sub_add_cancel] at he
    exact he.trans (add_le_add longB (shortB hU))
  have hC : ‖TCC‖ ≤ 1 + F := by
    have he := norm_add_le (TCC - TCC₀) TCC₀
    rw [sub_add_cancel] at he
    exact he.trans (add_le_add longC (shortC hV))
  have g := gram hh B C TBB TCC TBC TBC₀ diagB diagC cross hB hC
  exact ⟨g.1, g.2.trans (add_le_add le_rfl (shortBC hU))⟩

#print axioms angular_neighborhood
#print axioms gram_from_pieces

/-- L1125. Restrict the product to the physical band before extending
it continuously to all E. This does not require any behavior at k = 0. -/
def energyDensity (o : Fields M Λ) (q : Trial M Λ) (E : ℝ) : ℝ :=
  (‖o.product q.n₁ q.n₂ q.v
    (max (o.a / q.h) (min (o.b / q.h) (Real.sqrt E / q.h)))‖ / (2 * Real.pi)) ^ 2

theorem energy_continuous (o : Fields M Λ) (q : Trial M Λ) (hh : 0 < q.h)
    (cont : ContinuousOn (o.product q.n₁ q.n₂ q.v) (Icc (o.a / q.h) (o.b / q.h))) :
    Continuous (energyDensity o q) := by
  let φ : ℝ → ℝ := fun E => max (o.a / q.h) (min (o.b / q.h) (Real.sqrt E / q.h))
  have hc : Continuous φ := by unfold φ; fun_prop
  have range (E : ℝ) : φ E ∈ Icc (o.a / q.h) (o.b / q.h) :=
    ⟨le_max_left _ _, max_le (div_le_div_of_nonneg_right o.hab.le hh.le) (min_le_left _ _)⟩
  have h := cont.comp_continuous hc range
  exact (h.norm.div_const (2 * Real.pi)).pow 2

theorem data_norm_squared (o : Fields M Λ) (q : Trial M Λ) (hh : 0 < q.h) :
    (dataNorm o q) ^ 2 = q.h * ∫ k in o.a / q.h..o.b / q.h,
      k ^ 3 * energyDensity o q (q.h ^ 2 * k ^ 2) := by
  have hp := div_pos o.ha hh
  have hle := div_le_div_of_nonneg_right o.hab.le hh.le
  have hn : 0 ≤ ∫ k in Icc (o.a / q.h) (o.b / q.h), dataDensity o q k := by
    apply setIntegral_nonneg measurableSet_Icc
    intro k hk
    have hkp := hp.trans_le hk.1
    unfold dataDensity
    positivity
  rw [dataNorm, Real.sq_sqrt (mul_nonneg hh.le hn),
    intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc]
  congr 1
  apply setIntegral_congr_fun measurableSet_Icc
  intro k hk
  have hkp := hp.trans_le hk.1
  dsimp only [dataDensity, energyDensity]
  rw [ ← mul_pow q.h k,
    Real.sqrt_sq (mul_pos hh hkp).le, mul_comm q.h k,
    mul_div_cancel_right₀ _ hh.ne', min_eq_right hk.2, max_eq_right hk.1]

/-- L1111–1119. Connect the raw, three smoothing powers, fourth
replacement error, the true localized test and its compact uniformity.
No bound on the aggregate data or aggregate smoothing error is assumed.
The chart has to provide the measured product identity in energy space. -/
theorem measured_band_uniform {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (o : Fields M Λ) (n : M) (K : Set Phase) (hc : IsCompact K)
    (hp : ∀ z ∈ K, z.2 ≠ 0)
    (chart : ∀ z : Phase, z.2 ≠ 0 →
      ∃ r A D : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < A ∧ ∀ q, Allowed o n z r q →
      ContinuousOn (o.product q.n₁ q.n₂ q.v) (Icc (o.a / q.h) (o.b / q.h)) ∧
      ∃ (B : Signal →L[ℂ] Y) (TBB : Signal →L[ℂ] Signal) (rem : Signal)
        (raw x y z w : Y),
        B† ∘L B = ((4 * Real.pi * q.h : ℝ) : ℂ) ^ 2 • TBB ∧ ‖TBB‖ ≤ D ∧
        ((4 * Real.pi * q.h : ℝ) : ℂ) ^ 2 • (testOp o q q.F - rem) =
          (B†) (raw + (x + y + z + w)) ∧
        ‖raw‖ ^ 2 = (∫ E in o.a ^ 2..o.b ^ 2, energyDensity o q E) ∧
        ‖x‖ ≤ q.h ^ (1 + 7 / 16 : ℝ) * q.h ^ (1 / 8 : ℝ) * (A * quarter q.v) ∧
        ‖y‖ ≤ q.h ^ (1 + 2 * (7 / 16) : ℝ) * (A * quarter q.v) ∧
        ‖z‖ ≤ q.h ^ (1 + 7 / 16 : ℝ) * q.h ^ (1 / 4 : ℝ) * (A * quarter q.v) ∧
        ‖w‖ ≤ q.h ^ (3 / 2 : ℝ) * (A * quarter q.v) ∧
        ‖rem‖ ≤ Real.sqrt q.h * (A * quarter q.v)) :
    MeasuredGoal o n K := by
  apply compact_uniform hc
  intro p hp'
  obtain ⟨r, A, D, hr, hrs, hA, hlocal⟩ := chart p (hp p hp')
  refine ⟨r, (Real.sqrt D / (4 * Real.pi) + 1) * (Real.sqrt (2 / o.a ^ 2) + 4 * A),
    hr, by positivity, ?_⟩
  intro q hq
  obtain ⟨cont, B, TBB, rem, raw, x, y, z, w, diag, hB, test, normG, hx, hy, hz, hw, hrem⟩ :=
    hlocal q hq
  have hG := energy_continuous o q hq.hpos cont
  let e₂ : ℝ → ℝ := fun k => k ^ 3 * energyDensity o q (q.h ^ 2 * k ^ 2)
  have he : Continuous e₂ := by
    unfold e₂
    exact (continuous_id.pow 3).mul (hG.comp (continuous_const.mul (continuous_id.pow 2)))
  exact measured_from_band o.ha o.hab.le hq.hpos (hq.hsmall.le.trans hrs) hA.le
    (show 0 ≤ dataNorm o q from Real.sqrt_nonneg _) (show 0 ≤ quarter q.v from Real.sqrt_nonneg _)
    B TBB (testOp o q) q.F rem raw x y z w diag hB test (energyDensity o q) e₂ hG he
    (fun _ => sq_nonneg _) (fun _ _ => rfl) normG (data_norm_squared o q hq.hpos)
    hx hy hz hw hrem

#print axioms energy_continuous
#print axioms data_norm_squared
#print axioms measured_band_uniform

end MeasuredFamily

#print axioms smooth_uniform
#print axioms MeasuredFamily.shrink
#print axioms MeasuredFamily.compact_uniform
#print axioms MeasuredFamily.measured_uniform

/-- L548–552. Exponential majorization in Nicholson's representation.
The derivative of 2k sinh t is retained in the Jacobian. -/
theorem propagating_point {k Lamb j t : ℝ} (hk : 0 < k)
    (hj : |j| ≤ Lamb * k) (ht : 0 < t) :
    Real.cosh (2 * j * t) ≤ Real.exp (Lamb * (2 * k * Real.sinh t)) * Real.cosh t := by
  have h : |2 * j * t| ≤ Lamb * (2 * k * Real.sinh t) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos ht]
    calc
      _ ≤ (2 * (Lamb * k)) * Real.sinh t :=
        mul_le_mul (mul_le_mul_of_nonneg_left hj (by norm_num))
          (Real.self_le_sinh_iff.mpr ht.le) ht.le
          (mul_nonneg (by norm_num) ((abs_nonneg _).trans hj))
      _ = _ := by ring
  have h₁ := Real.exp_le_exp.mpr ((le_abs_self _).trans h)
  have h₂ := Real.exp_le_exp.mpr ((neg_le_abs _).trans h)
  have h₃ := le_mul_of_one_le_right
    (Real.exp_pos (Lamb * (2 * k * Real.sinh t))).le (Real.one_le_cosh t)
  rw [Real.cosh_eq]
  linarith

/-- L548–553. The convergence of the two K₀ integrals is a premise.
The change of variables and the k⁻¹ constant are deduced here.
The frequency Lamb can range anywhere in [0,1) where those inputs hold. -/
theorem propagating_hankel {k Lamb j : ℝ} (hk : 0 < k) (hj : |j| ≤ Lamb * k)
    (K : ℝ → ℝ) (H : ℂ)
    (positiveK : ∀ s : ℝ, 0 < s → 0 ≤ K s)
    (continuousW : ContinuousOn (fun s => Real.exp (Lamb * s) * K s) (Ioi 0))
    (integrableW : IntegrableOn (fun s => Real.exp (Lamb * s) * K s) (Ioi 0))
    (transformed : IntegrableOn (fun t =>
      (Real.exp (Lamb * (2 * k * Real.sinh t)) * K (2 * k * Real.sinh t)) *
        (2 * k * Real.cosh t)) (Ioi 0))
    (nicholson : ‖H‖ ^ 2 = 8 / Real.pi ^ 2 *
      ∫ t in Ioi (0 : ℝ), Real.cosh (2 * j * t) * K (2 * k * Real.sinh t)) :
    ‖H‖ ^ 2 ≤ 4 / (Real.pi ^ 2 * k) *
      ∫ s in Ioi (0 : ℝ), Real.exp (Lamb * s) * K s := by
  let φ := fun t : ℝ => 2 * k * Real.sinh t
  let ψ := fun t : ℝ => 2 * k * Real.cosh t
  let W := fun s : ℝ => Real.exp (Lamb * s) * K s
  have hφ : Continuous φ := by unfold φ; fun_prop
  have hk' : 0 < 2 * k := by positivity
  have hder (t : ℝ) : HasDerivAt φ (ψ t) t := (Real.hasDerivAt_sinh t).const_mul _
  have pos (t : ℝ) (ht : 0 < t) : 0 < φ t :=
    mul_pos hk' (Real.sinh_pos_iff.mpr ht)
  have lim : Filter.Tendsto φ Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.2 fun b => ?_
    filter_upwards [Filter.eventually_ge_atTop (b / (2 * k)),
      Filter.eventually_ge_atTop (0 : ℝ)] with t ht ht₀
    have hb := (div_le_iff₀ hk').mp (ht.trans (Real.self_le_sinh_iff.mpr ht₀))
    rw [mul_comm] at hb
    exact hb
  have range₁ : φ '' Ioi 0 ⊆ Ioi 0 := by
    rintro _ ⟨t, ht, rfl⟩
    exact pos t ht
  have range₂ : φ '' Ici 0 ⊆ Ici 0 := by
    rintro _ ⟨t, ht, rfl⟩
    exact mul_nonneg hk'.le (Real.sinh_nonneg_iff.mpr ht)
  have hw : IntegrableOn W (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (f := W) (by simp : ‖W (0 : ℝ)‖ₑ ≠ ⊤)).mpr integrableW
  have htr : IntegrableOn (fun t => (W ∘ φ) t * ψ t) (Ioi 0) := transformed
  have substFormula := integral_comp_mul_deriv_Ioi (f := φ) (f' := ψ) (g := W) (a := 0)
    hφ.continuousOn lim (fun t _ => (hder t).hasDerivWithinAt)
    (continuousW.mono range₁) (hw.mono_set range₂)
    ((integrableOn_Ici_iff_integrableOn_Ioi (f := fun t => (W ∘ φ) t * ψ t)
      (by rw [enorm_eq_nnnorm]; exact ENNReal.coe_ne_top :
        ‖(W ∘ φ) (0 : ℝ) * ψ 0‖ₑ ≠ ⊤)).mpr htr)
  rw [show φ 0 = 0 by simp [φ]] at substFormula
  have bound : 2 * k * (∫ t in Ioi (0 : ℝ), Real.cosh (2 * j * t) * K (φ t)) ≤
      ∫ s in Ioi (0 : ℝ), W s := by
    rw [← integral_const_mul, ← substFormula]
    refine integral_mono_of_nonneg ?_ htr ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg hk'.le (mul_nonneg (Real.cosh_pos _).le (positiveK _ (pos t ht)))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (propagating_point hk hj (show 0 < t from ht)) (positiveK _ (pos t ht))) hk'.le
      change 2 * k * (Real.cosh (2 * j * t) * K (φ t)) ≤ W (φ t) * ψ t
      dsimp only [W, ψ, φ] at h ⊢
      linarith only [h]
  rw [nicholson]
  calc
    _ ≤ 8 / Real.pi ^ 2 * ((∫ s in Ioi (0 : ℝ), W s) / (2 * k)) :=
      mul_le_mul_of_nonneg_left ((le_div_iff₀ hk').mpr
        (by rw [mul_comm]; exact bound)) (by positivity)
    _ = _ := by unfold W; field_simp [Real.pi_ne_zero] <;> ring

#print axioms propagating_point
#print axioms propagating_hankel

#print axioms defect_exclusion
#print axioms resolvent_jump
#print axioms total_field_difference
#print axioms synthesis_bound
#print axioms gram_diagonal
#print axioms gram_cross
#print axioms measured_test
#print axioms failed_cutoff_sequence
#print axioms TransportTest
#print axioms direct_of_transport
#print axioms nicholson_lower
#print axioms uniform_lower
#print axioms outgoing_multiplier
#print axioms parseval_multiplier
#print axioms comparison
#print axioms phase_gap
#print axioms angularMean
#print axioms ibp_mean
#print axioms high_mode
#print axioms row_energy
#print axioms smooth_rows
#print axioms smoothing_scales
#print axioms field_interpolation
#print axioms change_energy
#print axioms gram
#print axioms measured
#print axioms greenMode
#print axioms ComparisonGoal
#print axioms comparison_from_modes
end Helmholtz.Scattering
end
