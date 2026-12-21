import WaOscillation

/-! Lemma 3.1, line 613. Exponential separation is a legal test at all
complex frequencies, with no temporal endpoint restrictions. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate RealInnerProductSpace
namespace Helmholtz.WaveWindow.Control

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [InnerProductSpace ℝ X] [IsScalarTower ℝ ℂ X]   [CompleteSpace X]
variable {G : Relation X} {κ T : ℝ} {F W : Window X T} {x y : X}
open Complex (I)

def tensorTime (s : Window ℂ T) (x : X) : Window X T where
  toFun t := s t • x
  continuous_toFun := s.continuous.smul continuous_const

theorem tensor_apply (s : Window ℂ T) (x : X) (t : Icc (-T) (0:ℝ)) :
    tensorTime s x t = s t • x := rfl

theorem tensor_norm (s : Window ℂ T) (x : X) :
    ‖tensorTime s x‖ ≤ ‖s‖*‖x‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  rw [tensor_apply,norm_smul]
  exact mul_le_mul_of_nonneg_right (s.norm_coe_le_norm t) (norm_nonneg _)

theorem separated_flight (hG : SymmetricCore G κ) (h : G x y) (z : ℂ) :
    Flight G (fun t ↦ harmonicTime z t • x) (fun t ↦ (I*z*harmonicTime z t) • x)
      (fun t ↦ (-(z^2)*harmonicTime z t) • x)
      (fun t ↦ harmonicTime z t • y) (fun t ↦ (I*z*harmonicTime z t) • y) := by
  have he := harmonic_continuous z
  refine ⟨fun t ↦ (harmonic_deriv z t).smul_const x,
    fun t ↦ (velocity_deriv z t).smul_const x,
    fun t ↦ (harmonic_deriv z t).smul_const y,
    (continuous_const.mul he).smul continuous_const,
    (continuous_const.mul he).smul continuous_const,
    fun t ↦ hG.scale _ h,fun t ↦ hG.scale _ h,?_⟩
  intro f _ a b
  simp only [smul_smul,intervalIntegral.integral_smul_const]
  exact hG.scale _ h

theorem separated_trace (hG : SymmetricCore G κ) (h : G x y) (z : ℂ) (T : ℝ) :
    TracePair G T (tensorTime (oscillation T z) (y-z^2 • x)) ((I*z) • x) := by
  refine ⟨_,_,_,_,_,separated_flight hG h z,?_,?_⟩
  · intro t
    rw [tensor_apply,oscillation_value,smul_sub,smul_smul,neg_mul,neg_smul,
      mul_comm (z^2)]
    abel
  · rw [harmonic_zero,mul_one]

#print axioms tensor_apply
#print axioms tensor_norm
#print axioms separated_flight
#print axioms separated_trace
end Helmholtz.WaveWindow.Control
end
