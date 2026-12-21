import Helmholtz.P1S4FrozenAction

/-! Lemma 4.4, C. Exact normalization of the frozen representative.
This calculation is pointwise and has no exceptional set in time. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric FourierTransform
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Rows Helmholtz.P1S4Mode Helmholtz.P1S4Resolvent
open Helmholtz.P1S4Profile Helmholtz.P1S4Calculus Helmholtz.P1S4Wave
open scoped Real ComplexConjugate
namespace Helmholtz.P1S4Actual

variable {b : Symbol} {A R a c C h : ℝ} {χ : ℝ → ℝ}

theorem difference (p y ξ : Plane) :
    conj (mode y ξ) * mode p ξ = mode (p-y) ξ := by
  rw [conjugate,P1S4Centered.phase_eq,mode_eq,mode_eq,mode_eq,
    ← Complex.exp_add,inner_neg_left,inner_sub_left]
  congr 1
  push_cast
  ring

theorem column_lead (hh : 0 < h) (b : Symbol) (χ : ℝ → ℝ) (a : ℝ)
    (p y : Plane) (t : ℝ) :
    (h:ℂ)^2 * conj (𝓕⁻ (column b χ a h p t) y) =
      lead b χ a p (h⁻¹ • (p-y)) t := by
  let F := fun ζ : Plane => P1S4Radial.phase t (‖ζ‖^2/a) *
    factor b χ a p (h⁻¹ • (p-y)) ζ
  have he (ξ : Plane) : conj (mode y ξ * column b χ a h p t ξ) = F ((2*π*h) • ξ) := by
    have ho : mode (p-y) ξ = osc (h⁻¹ • (p-y)) ((2*π*h) • ξ) := by
      rw [mode_eq,osc,real_inner_smul_left,real_inner_smul_right]
      congr 3
      field_simp
    simp only [column,map_mul,starRingEnd_self_apply,← mul_assoc,difference,ho,F,P1S4Wave.factor]
    ring
  have ht : 0 < 2*π*h := by positivity
  rw [Real.fourierInv_eq_fourier_neg,Real.fourier_eq,← integral_conj]
  simp only [Circle.smul_def,smul_eq_mul,inner_neg_right,neg_neg,real_inner_comm y]
  change (h:ℂ)^2 * (∫ ξ, conj (mode y ξ * column b χ a h p t ξ)) = _
  simp_rw [he]
  rw [Measure.integral_comp_smul_of_nonneg volume F _ (hR := ht.le),
    finrank_euclideanSpace_fin,Complex.real_smul]
  change (h:ℂ)^2 * (↑(((2*π*h)^2:ℝ)⁻¹) * (∫ ξ, F ξ)) =
    ↑(((2*π)^2:ℝ)⁻¹) * (∫ ξ, F ξ)
  rw [mul_pow,mul_inv,Complex.ofReal_mul,Complex.ofReal_inv (h^2),Complex.ofReal_pow]
  have hn : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  field_simp

theorem frozen (hb : Budget (lift b) A R) (hh : 0 < h)
    (H : Profile χ) (N : Model (fun _ => a) h c C) (p : Plane) (t : ℝ) :
    ∃ G : Plane → ℂ, Continuous G ∧
      ⇑(propagator N.J χ h (-h*tau t) (packet hb hh p)) =ᵐ[volume] G ∧
      ∀ y, (h:ℂ)^2 * conj (G y) = lead b χ a p (h⁻¹ • (p-y)) t := by
  have hi := column_integrable hb hh H a p t
  have he := column_eq hb hh H N p t
  have hm := P1Quarter.inverse_rep _ (hi.congr he.symm)
  rw [fourierInv_fourier_eq] at hm
  refine ⟨𝓕⁻ (column b χ a h p t),?_,?_,fun y => column_lead hh b χ a p y t⟩
  · exact VectorFourier.fourierIntegral_continuous (L := -innerₗ Plane)
      Real.continuous_fourierChar continuous_inner.neg hi
  filter_upwards [hm] with y hy
  rw [hy,Real.fourierInv_eq_fourier_neg,Real.fourierInv_eq_fourier_neg,
    Real.fourier_eq,Real.fourier_eq]
  apply integral_congr_ae
  filter_upwards [he] with ξ hξ
  rw [hξ]

#print axioms difference
#print axioms column_lead
#print axioms frozen
end Helmholtz.P1S4Actual
end
