import CoGeometricOrders

/- Upper bounds of Lemma 5.9, lines 3072–3079. W has the
extra h^(-1) gain on either component of the exterior region. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ComplexConjugate ContDiff Polynomial
namespace Helmholtz.Concentration.MetricPair

def lineWeight (h θ p : ℝ) :=
  1+|Real.tan θ|/h+|p|/(h*|Real.cos θ|)

def intercept (z : Plane) (θ : ℝ) := z 1*Real.cos θ-z 0*Real.sin θ

theorem weight_basic {θ p h : ℝ} (hh : 0 < h) (hc : Real.cos θ ≠ 0) :
    1 ≤ lineWeight h θ p ∧ |Real.sin θ| + |p| ≤ h*lineWeight h θ p := by
  have hc' := abs_pos.mpr hc
  have hc1 := Real.abs_cos_le_one θ
  have h1 : |Real.sin θ| ≤ |Real.tan θ| := by
    rw [Real.tan_eq_sin_div_cos,abs_div]
    exact (le_div_iff₀ hc').mpr (mul_le_of_le_one_right (abs_nonneg _) hc1)
  have h2 : |p| ≤ |p|/|Real.cos θ| :=
    (le_div_iff₀ hc').mpr (mul_le_of_le_one_right (abs_nonneg _) hc1)
  have he : h*lineWeight h θ p = h+|Real.tan θ|+|p|/|Real.cos θ| := by
    unfold lineWeight
    field_simp <;> ring
  refine ⟨?_,by rw [he]; linarith⟩
  unfold lineWeight
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

theorem vertical_separation {z : Plane} {b θ d : ℝ} (hb : 0 ≤ b)
    (hz : ‖z‖ ≤ b) (hd : d ≤ |z 1|) :
    d ≤ (1+2*b)*(|Real.sin θ|+|intercept z θ|) := by
  have hx (i : Fin 2) : |z i| ≤ b := by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le z i).trans hz
  have he : z 1 = Real.cos θ*intercept z θ +
      Real.sin θ*(z 0*Real.cos θ + z 1*Real.sin θ) := by
    unfold intercept
    nlinarith [congrArg (fun x : ℝ => z 1*x) (Real.sin_sq_add_cos_sq θ)]
  have hs : |z 0*Real.cos θ + z 1*Real.sin θ| ≤ 2*b := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,two_mul]
    exact add_le_add
      ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ)).trans (hx 0))
      ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one θ)).trans (hx 1))
  apply hd.trans
  conv_lhs => rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  apply (add_le_add (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ))
    (mul_le_mul_of_nonneg_left hs (abs_nonneg _))).trans
  nlinarith [abs_nonneg (Real.sin θ),mul_nonneg hb (abs_nonneg (intercept z θ))]

theorem extra_gain {W h c : ℝ} {D r J s : ℕ}
    (hw : 1 ≤ W) (hh : 0 < h) (hc : 0 < c) (he : c ≤ h*W)
    (hs : s ≤ r) (hd : 2*r+J+4 ≤ D) :
    W^(1+2*s) / W^D ≤ (1/c)^(J+2) * h^(J+2) := by
  have hw' : 0 < W := zero_lt_one.trans_le hw
  have hle : (1/W) ≤ (1/c)*h := by
    rw [one_div,one_div]
    field_simp
    nlinarith
  apply le_trans _ (show (1/W)^(J+2) ≤ _ from by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hle _)
  rw [div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  exact pow_le_pow_right₀ hw (by omega)

#print axioms weight_basic
#print axioms vertical_separation
#print axioms extra_gain
end Helmholtz.Concentration.MetricPair
end
