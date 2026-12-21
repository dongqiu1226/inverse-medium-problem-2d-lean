import Helmholtz.SliceReconstruction

/-! Appendix B.1, lines 2902–2910, class C.
A rectangle in the closed upper half-plane requires continuity at the
real boundary only. Constants here are allowed to depend on the line. -/
noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology Interval
namespace Helmholtz.Concentration.Lines

def upper : Set ℂ := {z | 0 ≤ z.im}
def interiorUpper : Set ℂ := {z | 0 < z.im}

/-- Line 2907. The integral on the boundary is absolutely convergent. -/
theorem boundary_L1 {f : ℂ → ℂ} {C : ℝ} (hc : ContinuousOn f upper)
    (hdec : ∀ z ∈ upper, ‖f z‖ * (1 + ‖z‖^2) ≤ C) :
    Integrable (fun x : ℝ => f (x:ℂ)) volume := by
  have h₀ : Continuous (fun x : ℝ => f (x:ℂ)) :=
    hc.comp_continuous continuous_ofReal (fun x => by simp [upper])
  refine (integrable_inv_one_add_sq.const_mul C).mono' h₀.aestronglyMeasurable ?_
  filter_upwards with x
  change ‖f (x:ℂ)‖ ≤ C * (1+x^2)⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using
    hdec (x:ℂ) (by simp [upper])

/-- Line 2908. Total length of the three nonreal sides is 4R. -/
theorem rectangle_bound {f : ℂ → ℂ} {C R : ℝ} (hr : 0 < R)
    (hc : ContinuousOn f upper) (hd : DifferentiableOn ℂ f interiorUpper)
    (hdec : ∀ z ∈ upper, ‖f z‖ * (1+‖z‖^2) ≤ C) :
    ‖∫ x in (-R)..R, f (x:ℂ)‖ * R ≤ 4*C := by
  let z : ℂ := ⟨-R,0⟩
  let w : ℂ := ⟨R,R⟩
  have h₁ : [[z.re,w.re]] ×ℂ [[z.im,w.im]] ⊆ upper := by
    intro u hu
    have hy : u.im ∈ [[(0:ℝ),R]] := hu.2
    rw [uIcc_of_le hr.le] at hy
    exact hy.1
  have h₂ : Ioo (min z.re w.re) (max z.re w.re) ×ℂ
      Ioo (min z.im w.im) (max z.im w.im) ⊆ interiorUpper := by
    intro u hu
    have hy : min 0 R < u.im := hu.2.1
    rw [min_eq_left hr.le] at hy
    exact hy
  have E := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
    f z w (hc.mono h₁) (hd.mono h₂)
  let b : ℂ := ∫ x in (-R)..R, f (x:ℂ)
  let t : ℂ := ∫ x in (-R)..R, f ((x:ℂ) + R * I)
  let side := fun u : ℝ => ∫ y in (0:ℝ)..R, f ((u:ℂ) + y * I)
  have heq : b - t + I • side R - I • side (-R) = 0 := by
    simpa only [z,w,b,t,side,Complex.ofReal_zero,zero_mul,add_zero] using E
  have hs (u : ℂ) (hu : 0 ≤ u.im) (hu' : R ≤ ‖u‖) : ‖f u‖ ≤ C/R^2 := by
    apply (le_div_iff₀ (by positivity : 0 < R^2)).mpr
    exact (mul_le_mul_of_nonneg_left (by nlinarith : R^2 ≤ 1+‖u‖^2)
      (norm_nonneg _)).trans (hdec u hu)
  have ht : ‖t‖ ≤ C/R^2 * |R - -R| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x _
    apply hs _ (by simpa using hr.le)
    simpa [abs_of_pos hr] using Complex.abs_im_le_norm ((x:ℂ) + R*I)
  have he (u : ℝ) (hu : |u| = R) : ‖side u‖ ≤ C/R^2 * |R-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    rw [uIoc_of_le hr.le] at hy
    apply hs _ (by simpa using hy.1.le)
    simpa [hu] using Complex.abs_re_le_norm ((u:ℂ) + y*I)
  have ha := he R (abs_of_pos hr)
  have hb := he (-R) (by rw [abs_neg,abs_of_pos hr])
  have htri : ‖b‖ ≤ ‖t‖ + ‖side R‖ + ‖side (-R)‖ := by
    have hx : b = t - I • side R + I • side (-R) := by
      rw [← sub_eq_zero]
      convert heq using 1
      abel
    rw [hx]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_sub_le _ _) le_rfl).trans ?_
    simp only [norm_smul, Complex.norm_I, one_mul, le_refl]
  rw [show R - -R = 2*R by ring, abs_of_pos (by positivity : 0 < 2*R)] at ht
  rw [sub_zero, abs_of_pos hr] at ha hb
  change ‖b‖ * R ≤ 4*C
  refine (mul_le_mul_of_nonneg_right
    (htri.trans (add_le_add (add_le_add ht ha) hb)) hr.le).trans_eq ?_
  field_simp <;> ring

theorem upper_integral_zero {f : ℂ → ℂ} {C : ℝ} (hc : ContinuousOn f upper)
    (hd : DifferentiableOn ℂ f interiorUpper)
    (hdec : ∀ z ∈ upper, ‖f z‖ * (1+‖z‖^2) ≤ C) :
    (∫ x : ℝ, f (x:ℂ)) = 0 := by
  have hi := boundary_L1 hc hdec
  have ht : Tendsto (fun R : ℝ => ∫ x in (-R)..R, f (x:ℂ)) atTop
      (𝓝 (∫ x : ℝ, f (x:ℂ))) :=
    intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id
  by_contra hn
  let m := ‖∫ x : ℝ, f (x:ℂ)‖
  have hpos : 0 < m := norm_pos_iff.mpr hn
  have hl := ht.norm.eventually (Ioi_mem_nhds (half_lt_self hpos))
  obtain ⟨R,hr,hr',hr''⟩ :=
    ((eventually_gt_atTop (0:ℝ)).and ((eventually_gt_atTop (4*C/(m/2))).and hl)).exists
  have h₀ : 4*C < R * (m/2) := (div_lt_iff₀ (half_pos hpos)).mp hr'
  have h₁ : m/2 < ‖∫ x in (-R)..R, f (x:ℂ)‖ := hr''
  exact (not_lt_of_ge (rectangle_bound hr hc hd hdec))
    ((h₀.trans (mul_lt_mul_of_pos_left h₁ hr)).trans_eq (mul_comm _ _))

/-- Lines 2907–2908. The damping sign includes the real boundary. -/
theorem damped_norm {freq : ℝ} (hω : freq ≤ 0) {z : ℂ} (hz : z ∈ upper) :
    ‖Complex.exp (-I * (freq:ℂ) * z)‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  have he : (-I * (freq:ℂ) * z).re = freq * z.im := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [he]
  exact mul_nonpos_of_nonpos_of_nonneg hω hz

/-- Line 2908. No Fourier support conclusion is assumed. -/
theorem negative_mode {G : Plane → ℂ} {x v freq : ℝ} (hω : freq < 0)
    {H : ℂ → ℂ} {C : ℝ}
    (hc : ContinuousOn H upper) (hd : DifferentiableOn ℂ H interiorUpper)
    (hb : ∀ t : ℝ, H (t:ℂ) = G (shear v (x,t)))
    (hdec : ∀ z ∈ upper, ‖H z‖ * (1+‖z‖^2) ≤ C) :
    lineMode G v x freq = 0 := by
  let W := fun z : ℂ => Complex.exp (-I * (freq:ℂ) * z)
  have hw : Differentiable ℂ W := by unfold W; fun_prop
  have hE : ∀ z ∈ upper, ‖W z * H z‖ * (1+‖z‖^2) ≤ C := by
    intro z hz
    rw [norm_mul]
    have hB : ‖W z‖ * ‖H z‖ ≤ ‖H z‖ :=
      (mul_le_mul_of_nonneg_right (damped_norm hω.le hz) (norm_nonneg _)).trans_eq (one_mul _)
    exact (mul_le_mul_of_nonneg_right hB (by positivity)).trans (hdec z hz)
  have hzero := upper_integral_zero (f := fun z => W z * H z)
    (hw.continuous.continuousOn.mul hc) (hw.differentiableOn.mul hd) hE
  simpa only [lineMode, wave, W, hb, Complex.ofReal_mul, mul_assoc] using hzero

/-- Lines 2906–2942. Conditional on upper continuation and the real estimates. -/
theorem candidate_contour {c K : ℝ} {r D : ℕ}
    (hc : 0 < c) (hr : 6 ≤ r) (hD : max 20 (r+8) ≤ D)
    (hG : ContDiff ℝ D (Poles.candidate c (2*D)))
    (hg : ∃ C : ℝ, 0 < C ∧ ∀ i ≤ D, ∀ z : Plane,
      ‖iteratedFDeriv ℝ i (Poles.candidate c (2*D)) z‖ ≤ C * ((1 + |z 0| + |z 1|)^D)⁻¹)
    (hupper : ∀ v : ℝ, |v| < 1/c → ∀ x : ℝ, ∃ H : ℂ → ℂ, ∃ C : ℝ,
      ContinuousOn H upper ∧ DifferentiableOn ℂ H interiorUpper ∧
      (∀ t : ℝ, H (t:ℂ) = Poles.candidate c (2*D) (shear v (x,t))) ∧
      ∀ z ∈ upper, ‖H z‖ * (1+‖z‖^2) ≤ C)
    (hh : Integrable (hat (imagPart (Poles.candidate c (2*D)))) volume)
    (hq : ContDiff ℝ r (reconstructed (imagPart (Poles.candidate c (2*D)))))
    (hK : 0 ≤ K)
    (hdec : ∀ x y : ℝ, |reconstructed (imagPart (Poles.candidate c (2*D))) !₂[x,y]| *
      (1 + |y|)^2 ≤ K) :
    AreaWitness c r D (reconstructed (imagPart (Poles.candidate c (2*D))))
      (Poles.candidate c (2*D)) := by
  refine candidate_reconstruction hc hr hD hG hg ?_ hh hq hK hdec
  intro v hv x freq hω
  obtain ⟨H,C,hc',hd',hb',he'⟩ := hupper v hv x
  exact negative_mode hω hc' hd' hb' he'

#print axioms boundary_L1
#print axioms rectangle_bound
#print axioms upper_integral_zero
#print axioms damped_norm
#print axioms negative_mode
#print axioms candidate_contour
end Helmholtz.Concentration.Lines
end
