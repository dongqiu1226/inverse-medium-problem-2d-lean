import VerticalParts

/- Appendix B.1, Fourier reconstruction. A fixed L¹ majorant is used
for all the integrations by parts, including the zeroth order. The norm
of the vertical unit vector is one, so each step uses the same constant.
We estimate the actual angular-frequency transform, with factor 1/(2π). -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Lines

def major4 (z : Plane) : ℝ := (sizeAt z ^ 4)⁻¹

theorem major4_pos (z : Plane) : 0 < major4 z :=
  inv_pos.mpr (pow_pos (size_pos z) 4)

theorem major4_int : Integrable major4 volume := by
  have hc : Continuous (fun z : Plane => (major4 z : ℂ)) := by
    have hn (z : Plane) : sizeAt z ^ 4 ≠ 0 := (pow_pos (size_pos z) 4).ne'
    have hs : Continuous sizeAt := by unfold sizeAt; fun_prop
    exact Complex.ofRealCLM.continuous.comp ((hs.pow 4).inv₀ hn)
  have h := integrable_of_decay (D := 4) le_rfl hc (C := 1) zero_le_one (by
    intro z
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (major4_pos z), one_mul]
    exact le_refl (major4 z))
  have e : (fun z : Plane => ‖(major4 z : ℂ)‖) = major4 := by
    funext z
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (major4_pos z)]
  rw [← e]
  exact h.norm

def angularMass : ℝ :=
  1 + ‖((2*Real.pi : ℝ) : ℂ)⁻¹‖ * |∫ z, major4 z|

theorem angularMass_pos : 0 < angularMass := by
  unfold angularMass
  positivity

theorem lower_power {B : ℝ} (hB : 0 ≤ B) {p q : ℕ} (hq : q ≤ p) (z : Plane) :
    tailCap B p z ≤ tailCap B q z := by
  unfold tailCap
  apply mul_le_mul_of_nonneg_left _ hB
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (pow_pos (size_pos z) q) (pow_le_pow_right₀ (size_ge z) hq)

theorem hat_mass {f : Plane → ℂ} (hf : Continuous f) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ z, ‖f z‖ ≤ B * (sizeAt z ^ 4)⁻¹) (ξ : Plane) :
    ‖hat f ξ‖ ≤ angularMass * B := by
  have hi : Integrable f volume := integrable_of_decay (D := 4) le_rfl hf hB hb
  have he : ‖∫ z, modulated f ξ z‖ ≤ ∫ z, B * major4 z := by
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono (modulated_integrable hi ξ).norm (major4_int.const_mul B)
    intro z
    simpa [modulated,wave,Complex.norm_exp,norm_mul,major4] using hb z
  change ‖((2*Real.pi : ℝ) : ℂ)⁻¹ * ∫ z, modulated f ξ z‖ ≤ _
  rw [norm_mul]
  rw [integral_const_mul] at he
  apply (mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans
  let a := ‖((2*Real.pi : ℝ) : ℂ)⁻¹‖
  calc
    _ = (a * ∫ z, major4 z) * B := by unfold a; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hB
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) (norm_nonneg _)).trans
        (le_add_of_nonneg_left zero_le_one)

theorem unit_y : ‖(!₂[0,1] : Plane)‖ = 1 := by
  rw [EuclideanSpace.norm_eq,Fin.sum_univ_two]
  norm_num

/-- Shift by one spatial derivative. Its cost R² has already been
built into the recursive bounds, including all remaining directions. -/
theorem vertical_tail {p n : ℕ} (hp : 2 ≤ p) {f : Plane → ℂ} {B : ℝ}
    (h : JetCap (n+1) (tailCap B p) f) :
    JetCap n (tailCap B (p-2)) (along f (!₂[0,1] : Plane)) := by
  apply jet_mono (h.2 _)
  intro z
  unfold charge tailCap
  rw [unit_y,mul_one]
  have hn := (size_pos z).ne'
  nth_rw 1 [show p = p-2+2 by omega]
  rw [pow_add]
  exact le_of_eq (by field_simp)

theorem hat_vertical_power {n p : ℕ} (hp : 2*n+4 ≤ p) {f : Plane → ℂ}
    {B : ℝ} (hB : 0 ≤ B) (hf : ContDiff ℝ ∞ f) (h : JetCap n (tailCap B p) f)
    (ξ : Plane) : ‖hat f ξ‖ * |ξ 1|^n ≤ angularMass * B := by
  induction n generalizing p f with
  | zero =>
    rw [pow_zero,mul_one]
    exact hat_mass hf.continuous hB
      (fun z => (jet_value h z).trans (lower_power hB (by omega : 4 ≤ p) z)) ξ
  | succ n ih =>
    have hv := vertical_tail (by omega : 2 ≤ p) h
    have he := hat_vertical hf hB hB
      (fun z => (jet_value h z).trans (lower_power hB (by omega : 4 ≤ p) z))
      (fun z => (jet_value hv z).trans (lower_power hB (by omega : 4 ≤ p-2) z)) ξ
    have hk := ih (p := p-2) (f := along f (!₂[0,1] : Plane))
      (by omega) (smooth_along hf _) hv
    rw [he] at hk
    rw [pow_succ]
    exact le_trans (le_of_eq (by ring : ‖hat f ξ‖ * (|ξ 1|^n * |ξ 1|) =
      |ξ 1| * ‖hat f ξ‖ * |ξ 1|^n)) hk

theorem hat_vertical_weight {n p : ℕ} (hp : 2*n+4 ≤ p) {f : Plane → ℂ}
    {B : ℝ} (hB : 0 ≤ B) (hf : ContDiff ℝ ∞ f) (h : JetCap n (tailCap B p) f)
    (ξ : Plane) : ‖hat f ξ‖ * (1+|ξ 1|)^n ≤ 2^n * angularMass * B := by
  rcases le_total |ξ 1| 1 with hsmall | hlarge
  · have hz := hat_mass hf.continuous hB
      (fun z => (jet_value h z).trans (lower_power hB (by omega : 4 ≤ p) z)) ξ
    have hu := mul_le_mul hz
      (pow_le_pow_left₀ (by positivity : 0 ≤ 1+|ξ 1|) (by linarith : 1+|ξ 1| ≤ 2) n)
      (by positivity) ((norm_nonneg _).trans hz)
    exact hu.trans_eq (by ring)
  · have hz := hat_vertical_power hp hB hf h ξ
    calc
      _ ≤ ‖hat f ξ‖ * (2*|ξ 1|)^n := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith) _) (norm_nonneg _)
      _ = 2^n * (‖hat f ξ‖ * |ξ 1|^n) := by rw [mul_pow]; ring
      _ ≤ _ := by
        rw [mul_assoc (2^n : ℝ) angularMass B]
        exact mul_le_mul_of_nonneg_left hz (by positivity)

theorem smooth_imag {G : Plane → ℂ} (hs : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (imagPart G) :=
  Complex.ofRealCLM.contDiff.comp (Complex.imCLM.contDiff.comp hs)

/-- A vertical weight alone does not control a planar integral. Here the
support is the actual double cone of the imaginary part. -/
theorem candidate_hh {c : ℝ} (hc : 0 < c) {D : ℕ} (hd : 4 ≤ D) :
    Integrable (hat (imagPart (Poles.candidate c (2*D)))) volume := by
  let F := imagPart (Poles.candidate c (2*D))
  obtain ⟨B,hB,hb⟩ := candidate_cap hc D
  have hf : ContDiff ℝ ∞ F := smooth_imag (candidate_smooth c (2*D))
  have hj := jet_imag (candidate_smooth c (2*D)) hb
  have hm := angularMass_pos
  let C := (1+c)^D * (2^D * angularMass * B)
  have hC : 0 < C := by unfold C; positivity
  apply integrable_of_decay hd (hat_continuous (actual_density hc hd).2) hC.le
  intro ξ
  change ‖hat F ξ‖ ≤ C * (sizeAt ξ ^ D)⁻¹
  by_cases he : hat F ξ = 0
  · rw [he,norm_zero]
    exact mul_nonneg hC.le (inv_nonneg.mpr (pow_nonneg (size_pos ξ).le _))
  have ht : ξ ∈ tsupport (hat F) :=
    subset_closure (show ξ ∈ Function.support (hat F) from he)
  have hs : |ξ 0| ≤ c*|ξ 1| := actual_double_cone hc hd ht
  have hw : sizeAt ξ ≤ (1+c)*(1+|ξ 1|) := by unfold sizeAt; linarith
  have hv := hat_vertical_weight (by omega : 2*D+4 ≤ 3*(2*D+1)) hB.le hf hj ξ
  rw [← div_eq_mul_inv,le_div_iff₀ (pow_pos (size_pos ξ) _)]
  calc
    _ ≤ ‖hat F ξ‖ * ((1+c)*(1+|ξ 1|))^D := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (size_pos ξ).le hw _) (norm_nonneg _)
    _ = (1+c)^D * (‖hat F ξ‖*(1+|ξ 1|)^D) := by rw [mul_pow]; ring
    _ ≤ C := mul_le_mul_of_nonneg_left hv (by positivity)

#print axioms major4_pos
#print axioms major4_int
#print axioms angularMass_pos
#print axioms lower_power
#print axioms hat_mass
#print axioms unit_y
#print axioms vertical_tail
#print axioms hat_vertical_power
#print axioms hat_vertical_weight
#print axioms smooth_imag
#print axioms candidate_hh
end Helmholtz.Concentration.Lines
end
