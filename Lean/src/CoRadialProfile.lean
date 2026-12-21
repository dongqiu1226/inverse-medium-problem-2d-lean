import Helmholtz.Concentration

/-! Paper 1744–1746 and 1891–1904. Evaluate the two halves of an arbitrary
normalized power profile. The dividing radius will be either k⁻¹ or k^(-1/3).
No radial bound or uniformity in k is assumed. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ENNReal ComplexConjugate
namespace Helmholtz.Paper.Schur
open Helmholtz.Concentration

def loss (l s : ℝ) := l^(-(1/4:ℝ)) + min (s^(1/3:ℝ)) (s^(-(1/3:ℝ)))

def err (k r : ℝ) :=
  if 1 ≤ k*r then k*((k*r)^2)⁻¹ * loss (k*r) (r*Real.sqrt (k*r)) + (k*r)⁻¹
  else k+r⁻¹

def below (c p : ℝ) := (Ioo 0 c).indicator (fun r : ℝ ↦ r^p / c^(p+1))
def above (c p : ℝ) := (Ici c).indicator (fun r : ℝ ↦ r^p / c^(p+1))

theorem err_nonneg {k r : ℝ} (hk : 0 ≤ k) (hr : 0 ≤ r) : 0 ≤ err k r := by
  unfold err loss
  split <;> positivity

theorem err_measurable (k : ℝ) : Measurable (err k) := by
  unfold err loss
  apply Measurable.ite (measurableSet_le measurable_const (measurable_const.mul measurable_id))
  · fun_prop
  · fun_prop

theorem below_nonneg {c r : ℝ} (hc : 0 < c) (p : ℝ) : 0 ≤ below c p r := by
  by_cases h : r ∈ Ioo 0 c
  · rw [below,indicator_of_mem h]
    have hr : 0 < r := h.1
    positivity
  simp [below,h]

theorem above_nonneg {c r : ℝ} (hc : 0 < c) (p : ℝ) : 0 ≤ above c p r := by
  by_cases h : r ∈ Ici c
  · rw [above,indicator_of_mem h]
    have hr : 0 < r := hc.trans_le h
    positivity
  simp [above,h]

theorem below_mass {c p : ℝ} (hc : 0 < c) (hp : -1 < p) :
    Integrable (below c p) ∧ (∫ r, below c p r) = 1/(p+1) := by
  have hi : IntegrableOn (fun r : ℝ ↦ r^p) (Ioo 0 c) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hc).2 hp
  unfold IntegrableOn at hi
  refine ⟨(integrable_indicator_iff measurableSet_Ioo).2 (hi.div_const _),?_⟩
  have hz : 0 < p+1 := by linarith
  have h := integral_rpow (a:=0) (b:=c) (r:=p) (Or.inl hp)
  rw [intervalIntegral.integral_of_le hc.le,Real.zero_rpow hz.ne',sub_zero] at h
  unfold below
  rw [integral_indicator measurableSet_Ioo,integral_div,← integral_Ioc_eq_integral_Ioo,h]
  field_simp

theorem above_mass {c p : ℝ} (hc : 0 < c) (hp : p < -1) :
    Integrable (above c p) ∧ (∫ r, above c p r) = -1/(p+1) := by
  have hi : IntegrableOn (fun r : ℝ ↦ r^p) (Ici c) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (f := fun r : ℝ => r ^ p)
      (by simp : ‖c ^ p‖ₑ ≠ ∞)).2
      (integrableOn_Ioi_rpow_of_lt hp hc)
  unfold IntegrableOn at hi
  refine ⟨(integrable_indicator_iff measurableSet_Ici).2 (hi.div_const _),?_⟩
  have hz : p+1 ≠ 0 := by linarith
  unfold above
  rw [integral_indicator measurableSet_Ici,integral_div,integral_Ici_eq_integral_Ioi,
    integral_Ioi_rpow_of_lt hp hc]
  field_simp

#print axioms err_nonneg
#print axioms err_measurable
#print axioms below_nonneg
#print axioms above_nonneg
#print axioms below_mass
#print axioms above_mass
end Helmholtz.Paper.Schur
end
