import Helmholtz.ScaleIteration

/-! Lemma 4.4, manuscript 1010–1034, C. Interpolate the two pointwise
bounds on the rescaled difference and integrate an L¹ envelope in the
three rescaled variables. Both Schur masses have the same exact Jacobian.
The pointwise bounds, and the identification with the coarea symbol,
are distinct analytic obligations. -/
noncomputable section
open Set MeasureTheory Helmholtz.Nontrapping
namespace Helmholtz.P1Short

def weightT (s : ℝ) := (1 + ‖s‖) ^ (-(2:ℝ))
def weightZ (z : Plane) := (1 + ‖z‖) ^ (-(3:ℝ))

theorem time_integrable : Integrable weightT := by
  exact integrable_one_add_norm (by simp)

theorem space_integrable : Integrable weightZ := by
  exact integrable_one_add_norm (by simp; norm_num)

/-- Lossless separation of a degree-five radial majorant. -/
theorem weight_split (s : ℝ) (z : Plane) :
    (1 + ‖s‖ + ‖z‖) ^ (-(5:ℝ)) ≤ weightT s * weightZ z := by
  let r := 1 + ‖s‖ + ‖z‖
  have hr : 0 < r := by unfold r; positivity
  have hs : 1 + ‖s‖ ≤ r := by unfold r; simp
  have hz : 1 + ‖z‖ ≤ r := by unfold r; linarith [norm_nonneg s]
  change r ^ (-(5:ℝ)) ≤ _
  rw [show -(5:ℝ) = -2 + -3 by norm_num, Real.rpow_add hr]
  exact mul_le_mul (Real.rpow_le_rpow_of_nonpos (by positivity) hs (by norm_num))
    (Real.rpow_le_rpow_of_nonpos (by positivity) hz (by norm_num))
    (by positivity) (by unfold weightT; positivity)

/-- The rapid decay order is fixed before selecting the semiclassical scale. -/
theorem order_exists {ν : ℝ} (hv : ν < 1) :
    ∃ N : ℕ, 2*ν + 5 ≤ N*(1-ν) := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((2*ν+5)/(1-ν))
  exact ⟨N, ((div_lt_iff₀ (sub_pos.mpr hv)).mp hN).le⟩

theorem interpolate {A B h ν a r : ℝ} {N : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hh : 0 < h) (ha : 0 ≤ a)
    (hr : 1 ≤ r) (hv : 0 < ν) (hv' : ν < 1)
    (ho : 2*ν+5 ≤ N*(1-ν))
    (hf : a ≤ A*h*r^2)
    (hd : a ≤ B*r^(-(N:ℝ))) :
    a ≤ A^ν * B^(1-ν) * h^ν * r^(-(5:ℝ)) := by
  have hr' : 0 < r := zero_lt_one.trans_le hr
  calc
    a = a^ν * a^(1-ν) := by rw [← Real.rpow_add_of_nonneg ha hv.le
      (sub_nonneg.mpr hv'.le), show ν + (1-ν) = 1 by ring, Real.rpow_one]
    _ ≤ (A*h*r^2)^ν * (B*r^(-(N:ℝ)))^(1-ν) :=
      mul_le_mul (Real.rpow_le_rpow ha hf hv.le)
        (Real.rpow_le_rpow ha hd (sub_nonneg.mpr hv'.le)) (by positivity) (by positivity)
    _ = A^ν * B^(1-ν) * h^ν * r^((2:ℝ)*ν + -(N:ℝ)*(1-ν)) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hA.le hh.le, Real.mul_rpow hB.le (by positivity),
        Real.rpow_add hr', Real.rpow_mul hr'.le, Real.rpow_mul hr'.le,
        Real.rpow_two]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hr (by linarith only [ho])) (by positivity)

def massT := 1 + ∫ t, weightT t
def massZ := 1 + ∫ z, weightZ z

theorem time_mass : 0 < massT :=
  add_pos_of_pos_of_nonneg zero_lt_one (integral_nonneg fun t => by unfold weightT; positivity)

theorem space_mass : 0 < massZ :=
  add_pos_of_pos_of_nonneg zero_lt_one (integral_nonneg fun z => by unfold weightZ; positivity)

def envelope (h C : ℝ) (z : Plane) : ℝ := h⁻¹^2 * C * weightZ (h⁻¹ • z)

theorem envelope_mass {h C : ℝ} (hh : 0 < h) (hc : 0 ≤ C) :
    Integrable (envelope h C) ∧ (∫ z, envelope h C z) ≤ C * massZ := by
  refine ⟨(space_integrable.comp_smul (inv_ne_zero hh.ne')).const_mul _, ?_⟩
  unfold envelope massZ
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume weightZ
    h⁻¹ (hR := by positivity), smul_eq_mul]
  simp only [Plane, finrank_euclideanSpace, Fintype.card_fin]
  have he : h⁻¹^2 * C * ((h⁻¹^2)⁻¹ * (∫ z, weightZ z)) =
      C * (∫ z, weightZ z) := by field_simp
  rw [he]
  linarith

/-- Rescaling in both spatial dimensions cancels h⁻². -/
theorem scaled_schur (K : Plane → Plane → ℂ) (f g : Signal)
    {h C : ℝ} (hh : 0 < h) (hc : 0 < C)
    (hm : Measurable (Function.uncurry K))
    (hk : ∀ x y, ‖K x y‖ ≤ envelope h C (x-y))
    (rep : ∀ᵐ x : Plane ∂volume, Integrable (fun y => K x y * f y) ∧
      g x = ∫ y, K x y * f y) :
    ‖g‖ ≤ C * massZ * ‖f‖ := by
  obtain ⟨hi,hb⟩ := envelope_mass hh hc.le
  have hp := mul_pos hc space_mass
  have row (x : Plane) : Integrable (fun y => ‖K x y‖) ∧ (∫ y, ‖K x y‖) ≤ C*massZ := by
    have hm' : Measurable (fun y => K x y) :=
      hm.comp (measurable_const.prodMk measurable_id)
    have i := (hi.comp_sub_left x).mono_nonneg hm'.norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) (Filter.Eventually.of_forall (hk x))
    exact ⟨i, (integral_mono i (hi.comp_sub_left x) (hk x)).trans
      ((integral_sub_left_eq_self _ volume x).trans_le hb)⟩
  have col (y : Plane) : Integrable (fun x => ‖K x y‖) ∧ (∫ x, ‖K x y‖) ≤ C*massZ := by
    have hm' : Measurable (fun x => K x y) :=
      hm.comp (measurable_id.prodMk measurable_const)
    have i := (hi.comp_sub_right y).mono_nonneg hm'.norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) (Filter.Eventually.of_forall fun x => hk x y)
    exact ⟨i, (integral_mono i (hi.comp_sub_right y) (fun x => hk x y)).trans
      ((integral_sub_right_eq_self (μ := volume) _ y).trans_le hb)⟩
  have hi := schur K f g hp hp.le hm (Filter.Eventually.of_forall row)
    (Filter.Eventually.of_forall col) rep
  rwa [← sq, Real.sqrt_sq hp.le] at hi

/-- A single Schur estimate from a joint time/space bound. The kernel
is written after t = hs, z = (x-y)/h. -/
theorem from_space_time (D : Plane → Plane → ℝ → ℂ) (K : Plane → Plane → ℂ)
    (f g : Signal) {h C : ℝ} (hh : 0 < h) (hc : 0 < C)
    (hm : Measurable (Function.uncurry K))
    (he : ∀ x y, K x y = ((h⁻¹^2:ℝ):ℂ) * ∫ s, D x y s)
    (hD : ∀ x y s, ‖D x y s‖ ≤ C * (1 + ‖s‖ + ‖h⁻¹ • (x-y)‖) ^ (-(5:ℝ)))
    (rep : ∀ᵐ x : Plane ∂volume, Integrable (fun y => K x y * f y) ∧
      g x = ∫ y, K x y * f y) :
    ‖g‖ ≤ C * massT * massZ * ‖f‖ := by
  refine scaled_schur K f g hh (mul_pos hc time_mass) hm ?_ rep
  intro x y
  let z := h⁻¹ • (x-y)
  have hz : 0 ≤ weightZ z := by unfold weightZ; positivity
  have hb : ‖∫ s, D x y s‖ ≤ ∫ s, C * (weightT s * weightZ z) := by
    refine norm_integral_le_of_norm_le ((time_integrable.mul_const _).const_mul _) ?_
    exact Filter.Eventually.of_forall fun s =>
      (hD x y s).trans (mul_le_mul_of_nonneg_left (weight_split s z) hc.le)
  rw [integral_const_mul,integral_mul_const] at hb
  rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  unfold envelope
  rw [mul_assoc (h⁻¹^2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← mul_assoc] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by unfold massT; linarith) hc.le) hz)

/-- Full h^ν Schur gain for differences subject to freezing and rapid
product estimates, without a moving integration cutoff. -/
theorem freezing_gain (D : Plane → Plane → ℝ → ℂ) (K : Plane → Plane → ℂ)
    (f g : Signal) {h A B ν : ℝ} {N : ℕ} (hh : 0 < h) (ha : 0 < A) (hb : 0 < B)
    (hv : 0 < ν) (hv' : ν < 1) (ho : 2*ν+5 ≤ N*(1-ν))
    (hm : Measurable (Function.uncurry K))
    (he : ∀ x y, K x y = ((h⁻¹^2:ℝ):ℂ) * ∫ s, D x y s)
    (hf : ∀ x y s, ‖D x y s‖ ≤ A*h*(1+‖s‖)^2)
    (hd : ∀ x y s, ‖D x y s‖ ≤ B * (1 + ‖s‖ + ‖h⁻¹ • (x-y)‖) ^ (-(N:ℝ)))
    (rep : ∀ᵐ x : Plane ∂volume, Integrable (fun y => K x y * f y) ∧
      g x = ∫ y, K x y * f y) :
    ‖g‖ ≤ (A^ν * B^(1-ν) * massT * massZ) * h^ν * ‖f‖ := by
  rw [show A^ν * B^(1-ν) * massT * massZ * h^ν =
    A^ν * B^(1-ν) * h^ν * massT * massZ by ring]
  refine from_space_time D K f g hh (by positivity) hm he ?_ rep
  intro x y s
  refine interpolate ha hb hh (norm_nonneg _) ?_ hv hv' ho ?_ (hd x y s)
  · exact (le_add_of_nonneg_right (norm_nonneg _)).trans
      (le_add_of_nonneg_right (norm_nonneg _))
  · exact (hf x y s).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (norm_nonneg _)) 2)
      (by positivity))

#print axioms from_space_time
#print axioms freezing_gain

#print axioms time_integrable
#print axioms space_integrable
#print axioms weight_split
#print axioms order_exists
#print axioms interpolate
#print axioms time_mass
#print axioms space_mass
#print axioms envelope_mass
#print axioms scaled_schur
end Helmholtz.P1Short
end

