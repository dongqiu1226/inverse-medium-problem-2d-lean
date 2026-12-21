import Helmholtz.P1RayFourier
import Helmholtz.Interfaces

/-! Lemma 4.4, C. Frequency-to-kernel identity for a compact
frequency row and an integrable input in the project L² space. -/
noncomputable section
open MeasureTheory FourierTransform Helmholtz.Data Helmholtz.Interfaces
open scoped Real
namespace Helmholtz.P1S4Mode

def mode (x ξ : Plane) : ℂ := Real.fourierChar (inner ℝ x ξ)

def row (a : Plane → ℂ) (x y : Plane) :=
  ∫ ξ, mode (x-y) ξ * a ξ

theorem mode_eq (x ξ : Plane) :
    mode x ξ = Complex.exp (↑(2*π*inner ℝ x ξ) * Complex.I) := rfl

theorem mode_norm (x ξ : Plane) : ‖mode x ξ‖ = 1 := Circle.norm_coe _

theorem mode_continuous : Continuous (Function.uncurry mode) := by
  unfold Function.uncurry
  simp only [mode_eq]
  fun_prop

theorem identity (x : Plane) {a g : Plane → ℂ} (ha : Integrable a) (hg : Integrable g) :
    Integrable (fun y => row a x y * g y) ∧
      (∫ ξ, mode x ξ * a ξ * 𝓕 g ξ) = ∫ y, row a x y * g y := by
  let H := fun ξ y : Plane => mode (x-y) ξ * a ξ * g y
  have hi : Integrable (Function.uncurry H) ((volume : Measure Plane).prod volume) := by
    refine (ha.norm.mul_prod hg.norm).mono' ?_ ?_
    · have hc : Continuous (fun p : Plane × Plane => mode (x-p.2) p.1) :=
        by simp only [mode_eq]; fun_prop
      exact (hc.aestronglyMeasurable.mul ha.aestronglyMeasurable.comp_fst).mul
        hg.aestronglyMeasurable.comp_snd
    · filter_upwards with ⟨ξ,y⟩
      simp [Function.uncurry,H,mode_norm]
  have hr (y : Plane) : (∫ ξ, H ξ y) = row a x y * g y := by
    unfold H row
    rw [integral_mul_const]
  constructor
  · simp_rw [← hr]
    exact hi.integral_prod_right
  · simp_rw [← hr]
    rw [← integral_integral_swap hi]
    apply integral_congr_ae
    filter_upwards with ξ
    rw [Real.fourier_eq,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    simp only [H,mode,inner_sub_left]
    rw [sub_eq_add_neg,AddChar.map_add_eq_mul]
    simp only [Circle.smul_def,Circle.coe_mul,smul_eq_mul]
    ring

theorem physical (x : Plane) {a : Plane → ℂ} (ha : Integrable a) (g : State)
    (hg : Integrable (⇑g)) :
    Integrable (fun y => row a x y * g y) ∧
      (∫ ξ, mode x ξ * a ξ * 𝓕 g ξ) = ∫ y, row a x y * g y := by
  obtain ⟨hi,he⟩ := identity x ha hg
  refine ⟨hi,Eq.trans ?_ he⟩
  apply integral_congr_ae
  filter_upwards [P1RayFourier.integral_rep g hg] with ξ hξ
  rw [hξ]

#print axioms mode_eq
#print axioms mode_norm
#print axioms mode_continuous
#print axioms identity
#print axioms physical
end Helmholtz.P1S4Mode
end
