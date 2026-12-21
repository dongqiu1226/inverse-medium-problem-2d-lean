import CoPhysicalAngle

/- Lines 772, 780–787 and 1061–1068. A single continuous h and k.
Both branches of the prior are retained. The first exponent has
strict slack 1/80. The second exponent is critical. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ComplexConjugate
namespace Helmholtz.Paper.SmoothRows
open Helmholtz.Radial.Circle Helmholtz.Direct.Cut

def rho : ℝ := 39/40
def mu : ℝ := 7/16

theorem power_account :
    2*rho + 1/2 = 2+mu+1/80 ∧ rho*(5/2) = 2+mu ∧ 0 < mu := by
  norm_num [rho,mu]

theorem power_c11 {h : ℝ} (hh : 0 < h) (hs : h ≤ 1) :
    (h^rho)^2 * Real.sqrt h ≤ h^(2+mu) := by
  have he : (h^rho)^2 = h^(2*rho) := by rw [two_mul,Real.rpow_add hh,sq]
  rw [he,Real.sqrt_eq_rpow,← Real.rpow_add hh]
  exact Real.rpow_le_rpow_of_exponent_ge hh hs (by linarith [power_account.1])

theorem power_h52 {h : ℝ} (hh : 0 < h) :
    (h^rho)^(5/2:ℝ) = h^(2+mu) := by
  rw [← Real.rpow_mul hh.le,power_account.2.1]

theorem power_source {h : ℝ} (hh : 0 < h) :
    h^(2+mu) = h*h^(1+mu) ∧ h^(1+mu) = h*h^mu := by
  constructor
  · rw [show (2:ℝ)+mu=1+(1+mu) by ring,Real.rpow_add hh,Real.rpow_one]
  rw [Real.rpow_add hh,Real.rpow_one]

theorem sqrt_band {a k h : ℝ} (ha : 0 < a) (hk : 0 < k) (hh : 0 < h) (hl : a ≤ h*k) :
    1 / Real.sqrt k ≤ Real.sqrt h / Real.sqrt a := by
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hk) (Real.sqrt_pos.mpr ha),
    one_mul,← Real.sqrt_mul hh.le]
  exact Real.sqrt_le_sqrt hl

theorem scaled_synthesis {V : Synthesis} {C a k h : ℝ}
    (hc : 0 ≤ C) (ha : 0 < a) (hk : 0 < k) (hh : 0 < h) (hl : a ≤ h*k)
    (hv : ‖V‖ ≤ C / Real.sqrt k) (g : CircleL2) :
    ‖V g‖ ≤ (C/Real.sqrt a)*Real.sqrt h*‖g‖ := by
  apply (V.le_opNorm g).trans
  refine mul_le_mul_of_nonneg_right (hv.trans ?_) (norm_nonneg _)
  calc
    _ = C * (1/Real.sqrt k) := by ring
    _ ≤ C * (Real.sqrt h / Real.sqrt a) :=
      mul_le_mul_of_nonneg_left (sqrt_band ha hk hh hl) hc
    _ = _ := by ring

theorem scaled_resolvent {D C h k b : ℝ} {R : Resolvent} {u : Space} {g : CircleL2}
    (hk : 0 < k) (hh : 0 < h) (hb : h*k ≤ b) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hr : ‖R‖ ≤ C/k) (hu : ‖u‖ ≤ D*h^(2+mu)*‖g‖) :
    ‖(-((k:ℂ)^2)) • R u‖ ≤ (C*b*D)*h^(1+mu)*‖g‖ := by
  rw [norm_smul,norm_neg,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk]
  calc
    _ ≤ k^2 * ((C/k)*(D*h^(2+mu)*‖g‖)) :=
      mul_le_mul_of_nonneg_left ((R.le_opNorm u).trans
        (mul_le_mul hr hu (norm_nonneg _) (by positivity))) (sq_nonneg _)
    _ = (C*(h*k)*D)*h^(1+mu)*‖g‖ := by
      rw [(power_source hh).1]
      field_simp <;> ring
    _ ≤ _ := by
      have h0 := mul_le_mul_of_nonneg_left hb hc
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h0 hd) (by positivity)) (norm_nonneg _)

#print axioms power_account
#print axioms power_c11
#print axioms power_h52
#print axioms power_source
#print axioms sqrt_band
#print axioms scaled_synthesis
#print axioms scaled_resolvent
end Helmholtz.Paper.SmoothRows
end
