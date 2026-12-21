import SeparatedCubics

/- Appendix B.1, lines 2904–2932. The actual cone, the two-sided cone of the
imaginary part, and the strip support use just zeroth-order decay.
These statements are independent of any missing estimates for derivatives. -/
noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology Interval
namespace Helmholtz.Concentration.Lines

theorem actual_modes {c : ℝ} (hc : 0 < c) {D : ℕ} (hd : 4 ≤ D)
    (v : ℝ) (hv : |v| < 1/c) (x freq : ℝ) (hω : freq < 0) :
    lineMode (Poles.candidate c (2*D)) v x freq = 0 := by
  obtain ⟨C,hC,h⟩ := candidate_value_order hc D
  have hb := extension_continuous hc hv (candidate_smooth c (2*D)).continuous x
  obtain ⟨K,hK⟩ := extension_decay hc hv hb
    (real_decay (by omega) hC.le h v x)
  exact negative_mode hω hb (extension_holomorphic hc hv (2*D) x)
    (extension_real c (2*D) x v) hK

theorem actual_cone {c : ℝ} (hc : 0 < c) {D : ℕ} (hd : 4 ≤ D) :
    tsupport (hat (Poles.candidate c (2*D))) ⊆
      {ξ : Plane | |ξ 0|/c ≤ ξ 1} :=
  cone hc (candidate_integrable hc hd) (actual_modes hc hd)

theorem actual_double_cone {c : ℝ} (hc : 0 < c) {D : ℕ} (hd : 4 ≤ D) :
    tsupport (hat (imagPart (Poles.candidate c (2*D)))) ⊆
      {ξ : Plane | |ξ 0| ≤ c*|ξ 1|} :=
  double_cone hc (candidate_integrable hc hd) (actual_cone hc hd)

theorem actual_strip {c : ℝ} (hc : 0 < c) {D : ℕ} (hd : 4 ≤ D) :
    tsupport (reconstructed (imagPart (Poles.candidate c (2*D)))) ⊆
      {z : Plane | |z 0| ≤ c} :=
  reconstructed_strip (inverse_strip (actual_double_cone hc hd))

theorem actual_density {c : ℝ} (hc : 0 < c) {D : ℕ} (hd : 4 ≤ D) :
    Continuous (imagPart (Poles.candidate c (2*D))) ∧
    Integrable (imagPart (Poles.candidate c (2*D))) volume := by
  have hc' : Continuous (imagPart (Poles.candidate c (2*D))) := by
    have h := (candidate_smooth c (2*D)).continuous
    exact Complex.continuous_ofReal.comp (Complex.continuous_im.comp h)
  refine ⟨hc', (candidate_integrable hc hd).norm.mono' hc'.aestronglyMeasurable ?_⟩
  filter_upwards with z
  simpa only [imagPart, Complex.norm_real, Real.norm_eq_abs] using
    (Complex.abs_im_le_norm (Poles.candidate c (2*D) z))

/-- All assertions here have only the numerical hypotheses on c and D.
No claim about differentiability or compactness of the inverse is included. -/
theorem actual_cone_and_area {c : ℝ} (hc : 0 < c) {D : ℕ} (hd : 4 ≤ D) :
    let G := Poles.candidate c (2*D)
    (fun s => (G s).im) ≠ 0 ∧
    volume (tsupport (fun s => (G s).im)) < ⊤ ∧
    Integrable G volume ∧
    tsupport (hat G) ⊆ {ξ : Plane | |ξ 0|/c ≤ ξ 1} ∧
    tsupport (hat (imagPart G)) ⊆ {ξ : Plane | |ξ 0| ≤ c*|ξ 1|} ∧
    tsupport (reconstructed (imagPart G)) ⊆ {z : Plane | |z 0| ≤ c} := by
  obtain ⟨hn,hf⟩ := Poles.candidate_nonzero_finite hc (2*D)
  exact ⟨hn,hf,candidate_integrable hc hd,actual_cone hc hd,
    actual_double_cone hc hd,actual_strip hc hd⟩

/-- Only the Fourier L¹ hypothesis remains for the line equation. In
particular no continuity of the line projection has been assumed. -/
theorem actual_line {c : ℝ} (hc : 0 < c) {D : ℕ} (hd : 4 ≤ D)
    (hh : Integrable (hat (imagPart (Poles.candidate c (2*D)))) volume) :
    lineIntegral (reconstructed (imagPart (Poles.candidate c (2*D)))) =
      fun s => (Poles.candidate c (2*D) s).im := by
  obtain ⟨hf,hi⟩ := actual_density hc hd
  funext s
  rw [line_from_inversion hf hi hh]
  exact Complex.ofReal_re _

theorem actual_inverse_nonzero {c : ℝ} (hc : 0 < c) {D : ℕ} (hd : 4 ≤ D)
    (hh : Integrable (hat (imagPart (Poles.candidate c (2*D)))) volume) :
    reconstructed (imagPart (Poles.candidate c (2*D))) ≠ 0 ∧
    volume (tsupport (lineIntegral
      (reconstructed (imagPart (Poles.candidate c (2*D)))))) < ⊤ := by
  obtain ⟨hn,hf⟩ := Poles.candidate_nonzero_finite hc (2*D)
  have he := actual_line hc hd hh
  refine ⟨?_,by rw [he]; exact hf⟩
  intro hz
  rw [hz] at he
  apply hn
  rw [← he]
  funext s
  simp [lineIntegral]

#print axioms actual_modes
#print axioms actual_cone
#print axioms actual_double_cone
#print axioms actual_strip
#print axioms actual_density
#print axioms actual_cone_and_area
#print axioms actual_line
#print axioms actual_inverse_nonzero
end Helmholtz.Concentration.Lines
end
