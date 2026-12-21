import Helmholtz.CubicWitness

/-!
Appendix B.1, lines 2894–2919. Class C.
The line parameter is p. In the shear (x,p) ↦ (x+v p,p) the two-dimensional
Fourier phase separates into the transverse frequency ξ₀ and v ξ₀ + ξ₁.
This file uses the manuscript's angular frequency and two-dimensional
normalization. The negative-frequency line estimate itself is not assumed
to be a theorem of the public libraries.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ComplexConjugate
namespace Helmholtz.Concentration.Lines

abbrev pairMeasure : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod (volume : Measure ℝ)

def shear (v : ℝ) (z : ℝ × ℝ) : Plane := !₂[v*z.2 + z.1,z.2]

/-- The determinant-one shear preserves ambient Lebesgue measure. -/
theorem preserve (v : ℝ) : MeasurePreserving (shear v) pairMeasure volume := by
  have H : MeasurePreserving (fun p : ℝ × ℝ => (p.1,v*p.1+p.2)) pairMeasure pairMeasure :=
    (MeasurePreserving.id (volume : Measure ℝ)).skew_product
      (g := fun x y : ℝ => v*x+y) (by unfold Function.uncurry; fun_prop)
      (Eventually.of_forall fun x => map_add_left_eq_self volume (v*x))
  have S : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) pairMeasure pairMeasure :=
    Measure.measurePreserving_swap
  have A := (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  rw [Measure.volume_eq_prod] at A
  exact A.comp (S.comp (H.comp S))

/-- Four powers already supply a product majorant. The application uses
D ≥ 20 and therefore does not require any extra decay. -/
theorem product_majorant {D : ℕ} (hD : 4 ≤ D) (x y : ℝ) :
    ((1+|x|+|y|)^D)⁻¹ ≤ (1+x^2)⁻¹ * (1+y^2)⁻¹ := by
  have hx : 1+x^2 ≤ (1+|x|+|y|)^2 := by
    nlinarith [sq_abs x, abs_nonneg x, abs_nonneg y, mul_nonneg (abs_nonneg x) (abs_nonneg y)]
  have hy : 1+y^2 ≤ (1+|x|+|y|)^2 := by
    nlinarith [sq_abs y, abs_nonneg x, abs_nonneg y, mul_nonneg (abs_nonneg x) (abs_nonneg y)]
  rw [← mul_inv, ← one_div, ← one_div ((1+x^2)*(1+y^2))]
  apply one_div_le_one_div_of_le (by positivity)
  calc
    (1+x^2)*(1+y^2) ≤ (1+|x|+|y|)^2 * (1+|x|+|y|)^2 :=
      mul_le_mul hx hy (by positivity) (by positivity)
    _ = (1+|x|+|y|)^4 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith [abs_nonneg x,abs_nonneg y]) hD

/-- Integrability follows from the same pointwise bound as the
zeroth derivative in the paper. -/
theorem integrable_of_decay {G : Plane → ℂ} {D : ℕ} (hD : 4 ≤ D)
    (hG : Continuous G) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ z : Plane, ‖G z‖ ≤ C * ((1+|z 0|+|z 1|)^D)⁻¹) :
    Integrable G volume := by
  apply ((preserve 0).integrable_comp hG.aestronglyMeasurable).mp
  have hi := (integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq).const_mul C
  refine hi.mono' (hG.measurable.comp (preserve 0).measurable).aestronglyMeasurable ?_
  filter_upwards with z
  refine (hb (shear 0 z)).trans (mul_le_mul_of_nonneg_left ?_ hC)
  change ((1+|0*z.2+z.1|+|z.2|)^D)⁻¹ ≤ (1+z.1^2)⁻¹ * (1+z.2^2)⁻¹
  rw [zero_mul,zero_add]
  exact product_majorant hD z.1 z.2

def wave (t : ℝ) := Complex.exp (-Complex.I * (t:ℂ))

def modulated (G : Plane → ℂ) (ξ z : Plane) : ℂ := wave (inner ℝ z ξ) * G z

theorem modulated_integrable {G : Plane → ℂ} (hG : Integrable G volume) (ξ : Plane) :
    Integrable (modulated G ξ) volume := by
  have hw : Continuous (fun z : Plane => wave (inner ℝ z ξ)) := by unfold wave; fun_prop
  refine hG.norm.mono' (hw.aestronglyMeasurable.mul hG.aestronglyMeasurable) ?_
  filter_upwards with z
  simp [modulated,wave,norm_mul,Complex.norm_exp]

theorem split_phase (v x p : ℝ) (ξ : Plane) :
    wave (inner ℝ (shear v (x,p)) ξ) =
      wave (x * ξ 0) * wave ((v*ξ 0+ξ 1)*p) := by
  have he : inner ℝ (shear v (x,p)) ξ = x*ξ 0 + (v*ξ 0+ξ 1)*p := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, Real.inner_apply]
    change (v*p+x)*ξ 0 + p*ξ 1 = _
    ring
  rw [he]
  unfold wave
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]

/-- Lines 2906–2909. These are the scalar line integrals to be evaluated
by a contour argument, not the Fourier support conclusion in two variables. -/
def lineMode (G : Plane → ℂ) (v x freq : ℝ) : ℂ :=
  ∫ p : ℝ, wave (freq*p) * G (shear v (x,p))

theorem shear_formula {G : Plane → ℂ} (hG : Integrable G volume) (ξ : Plane) (v : ℝ) :
    hat G ξ = ((2*Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ x : ℝ, wave (x * ξ 0) * lineMode G v x (v*ξ 0+ξ 1) := by
  have hf := modulated_integrable hG ξ
  have h := preserve v
  have he : (∫ z : Plane, modulated G ξ z) =
      ∫ z : ℝ × ℝ, modulated G ξ (shear v z) ∂pairMeasure := by
    calc
      _ = ∫ z : Plane, modulated G ξ z ∂Measure.map (shear v) pairMeasure := by rw [h.map_eq]
      _ = _ := integral_map h.measurable.aemeasurable
        (by rw [h.map_eq]; exact hf.aestronglyMeasurable)
  change ((2*Real.pi : ℝ) : ℂ)⁻¹ * (∫ z : Plane, modulated G ξ z) = _
  rw [he]
  have hi : Integrable (fun z : ℝ × ℝ => modulated G ξ (shear v z)) pairMeasure :=
    h.integrable_comp_of_integrable hf
  rw [integral_prod _ hi]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  unfold lineMode
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  simp only [Function.comp_apply, modulated, split_phase, mul_assoc]

/-- Lines 2908–2910. Passing to closed support is essential at zero frequency. -/
theorem halfspace {G : Plane → ℂ} (hG : Integrable G volume) {v : ℝ}
    (h : ∀ x freq : ℝ, freq < 0 → lineMode G v x freq = 0) :
    ∀ ξ ∈ tsupport (hat G), 0 ≤ v*ξ 0+ξ 1 := by
  have hsub : tsupport (hat G) ⊆ {ξ : Plane | 0 ≤ v*ξ 0+ξ 1} := by
    apply closure_minimal _ (isClosed_le continuous_const (by fun_prop))
    intro ξ hξ
    change 0 ≤ v*ξ 0+ξ 1
    by_contra! hn
    apply hξ
    rw [shear_formula hG ξ v]
    have hz (x : ℝ) := h x _ hn
    simp only [hz, mul_zero, integral_zero]
  exact fun ξ hξ => hsub hξ

/-- Lines 2908–2910. Uniformly across all open direction parameters. -/
theorem cone {G : Plane → ℂ} {c : ℝ} (hc : 0 < c) (hG : Integrable G volume)
    (hl : ∀ v : ℝ, |v| < 1/c → ∀ x freq : ℝ, freq < 0 → lineMode G v x freq = 0) :
    tsupport (hat G) ⊆ {ξ : Plane | |ξ 0|/c ≤ ξ 1} :=
  fun ξ hξ => cone_from_lines hc (fun v hv => halfspace hG (hl v hv) ξ hξ)

def imagPart (G : Plane → ℂ) (s : Plane) : ℂ := ((G s).im : ℂ)

theorem phase_conj (z ξ : Plane) :
    conj (wave (inner ℝ z (-ξ))) = wave (inner ℝ z ξ) := by
  simp only [wave, inner_neg_right, ← Complex.exp_conj, map_mul, map_neg,
    Complex.conj_I, Complex.ofReal_neg, Complex.conj_ofReal, neg_neg, mul_neg, neg_mul]

/-- Line 2911. Complex conjugation reverses frequency. The normalization
constant is real and the 2 i comes from extracting the imaginary part. -/
theorem hat_imaginary {G : Plane → ℂ} (hi : Integrable G volume) (ξ : Plane) :
    hat (imagPart G) ξ = (hat G ξ - conj (hat G (-ξ))) / (2*Complex.I) := by
  have hcon : Integrable (fun z => conj (modulated G (-ξ) z)) volume := by
    have hh := modulated_integrable hi (-ξ)
    exact hh.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable
      hh.aestronglyMeasurable) (Eventually.of_forall fun z => by simp)
  have hid (z : Plane) : modulated (imagPart G) ξ z =
      (modulated G ξ z - conj (modulated G (-ξ) z)) / (2*Complex.I) := by
    unfold modulated imagPart
    rw [Complex.im_eq_sub_conj, map_mul, phase_conj, ← mul_sub, mul_div_assoc]
  let N : ℂ := ((2*Real.pi : ℝ) : ℂ)⁻¹
  have hn : conj N = N := by
    unfold N
    rw [map_inv₀, Complex.conj_ofReal]
  change N * (∫ z, modulated (imagPart G) ξ z) =
    (N * (∫ z, modulated G ξ z) - conj (N * (∫ z, modulated G (-ξ) z))) / (2*Complex.I)
  simp_rw [hid]
  rw [integral_div, integral_sub (modulated_integrable hi ξ) hcon, integral_conj,
    map_mul, hn, ← mul_sub, mul_div_assoc]

/-- Lines 2911 and 2917–2919. At η = 0 the assertion includes the cone vertex. -/
theorem double_cone {G : Plane → ℂ} {c : ℝ} (hc : 0 < c)
    (hi : Integrable G volume)
    (hs : tsupport (hat G) ⊆ {ξ : Plane | |ξ 0|/c ≤ ξ 1}) :
    tsupport (hat (imagPart G)) ⊆ {ξ : Plane | |ξ 0| ≤ c*|ξ 1|} := by
  have he (ξ : Plane) (hξ : hat G ξ ≠ 0) : |ξ 0| ≤ c*|ξ 1| := by
    have hx : |ξ 0|/c ≤ ξ 1 :=
      hs (subset_closure (show ξ ∈ Function.support (hat G) from hξ))
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp (hx.trans (le_abs_self _))
  apply closure_minimal _ (isClosed_le (by fun_prop) (by fun_prop))
  intro ξ hξ
  change |ξ 0| ≤ c*|ξ 1|
  by_contra h
  have hi₁ : hat G ξ = 0 := by
    by_contra hn
    exact h (he ξ hn)
  have hi₂ : hat G (-ξ) = 0 := by
    by_contra hn
    apply h
    simpa only [PiLp.neg_apply, abs_neg] using he (-ξ) hn
  apply hξ
  rw [hat_imaginary hi ξ, hi₁, hi₂, map_zero, sub_zero, zero_div]

def root : ℂ := (Real.sqrt (2*Real.pi) : ℂ)

def slice (F : Plane → ℂ) (x η : ℝ) : ℂ :=
  ((|η| : ℝ) : ℂ) / root * hat F !₂[η*x,η]

def inverseSlice (F : Plane → ℂ) (z : Plane) : ℂ :=
  root⁻¹ * ∫ η : ℝ, wave (-(z 1*η)) * slice F (z 0) η

/-- Line 2919. No exceptional direction at η=0 is removed from the support. -/
theorem inverse_strip {F : Plane → ℂ} {c : ℝ}
    (hs : tsupport (hat F) ⊆ {ξ : Plane | |ξ 0| ≤ c*|ξ 1|}) :
    tsupport (inverseSlice F) ⊆ {z : Plane | |z 0| ≤ c} := by
  apply closure_minimal _ (isClosed_le (by fun_prop) continuous_const)
  intro z hz
  change |z 0| ≤ c
  by_contra h
  have hzero (η : ℝ) : slice F (z 0) η = 0 := by
    by_cases he : η = 0
    · simp [slice,he]
    have hn : hat F !₂[η*z 0,η] = 0 := by
      by_contra hne
      exact h (slice_strip he
        (show |η*z 0| ≤ c*|η| from hs (subset_closure
          (show (!₂[η*z 0,η] : Plane) ∈ Function.support (hat F) from hne))))
    rw [slice, hn, mul_zero]
  apply hz
  simp [inverseSlice,hzero]

/-- Lines 2925–2930. The change of variable ξ = η x uses |η| and works
for both signs of the frequency. -/
theorem slice_change (F : Plane → ℂ) (σ : ℝ) {η : ℝ} (hη : η ≠ 0) :
    (∫ x : ℝ, wave (-(σ*η*x)) * slice F x η) =
      root⁻¹ * ∫ t : ℝ, wave (-(σ*t)) * hat F !₂[t,η] := by
  let g := fun t : ℝ => wave (-(σ*t)) * hat F !₂[t,η]
  have e (x : ℝ) : wave (-(σ*η*x)) * slice F x η =
      ((|η| : ℝ) : ℂ) / root * g (η*x) := by
    unfold g slice
    rw [mul_assoc σ η x]
    ring
  simp_rw [e]
  rw [integral_const_mul, Measure.integral_comp_mul_left, abs_inv,
    Complex.real_smul, Complex.ofReal_inv]
  change ((|η| : ℝ) : ℂ) / root * (((|η| : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, g t)) = root⁻¹ * (∫ t : ℝ, g t)
  have hn : ((|η| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (abs_ne_zero.mpr hη)
  rw [div_eq_mul_inv, mul_comm ((|η| : ℝ) : ℂ) root⁻¹, mul_assoc, ← mul_assoc ((|η| : ℝ) : ℂ),
    mul_inv_cancel₀ hn, one_mul]

/-- Lines 2894–2919. Apply the cone calculation to the manuscript's
finite-order decay bound, then pass to the strip on inverse transformation. -/
theorem strip_of_lines {G : Plane → ℂ} {D : ℕ} {c : ℝ} (hc : 0 < c) (hD : 4 ≤ D)
    (hG : ContDiff ℝ D G)
    (hg : ∃ C : ℝ, 0 < C ∧ ∀ i ≤ D, ∀ z : Plane,
      ‖iteratedFDeriv ℝ i G z‖ ≤ C * ((1 + |z 0| + |z 1|)^D)⁻¹)
    (hl : ∀ v : ℝ, |v| < 1/c → ∀ x freq : ℝ, freq < 0 → lineMode G v x freq = 0) :
    (∀ ξ ∈ tsupport (hat G), ∀ v : ℝ, |v| < 1/c → 0 ≤ v * ξ 0 + ξ 1) ∧
    tsupport (inverseSlice (imagPart G)) ⊆ {z : Plane | |z 0| ≤ c} := by
  obtain ⟨C,hC,h⟩ := hg
  have hi := integrable_of_decay hD hG.continuous hC.le
    (fun z => by simpa only [norm_iteratedFDeriv_zero] using h 0 (Nat.zero_le D) z)
  exact ⟨fun ξ hξ v hv => halfspace hi (hl v hv) ξ hξ,
    inverse_strip (double_cone hc hi (cone hc hi hl))⟩

#print axioms preserve
#print axioms product_majorant
#print axioms integrable_of_decay
#print axioms modulated_integrable
#print axioms split_phase
#print axioms shear_formula
#print axioms halfspace
#print axioms cone
#print axioms phase_conj
#print axioms hat_imaginary
#print axioms double_cone
#print axioms inverse_strip
#print axioms slice_change
#print axioms strip_of_lines
end Helmholtz.Concentration.Lines
end
