import WaSeparated

/-! Lemma 3.1, lines 613–619. Apply the single time-dual functional to the
operator-valued exponential. This gives holomorphy in the full dual norm. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate RealInnerProductSpace
namespace Helmholtz.WaveWindow.Control

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [InnerProductSpace ℝ X] [IsScalarTower ℝ ℂ X]   [CompleteSpace X]
variable {G : Relation X} {κ T : ℝ} {F W : Window X T} {x y : X}
open Complex (I)

def signalMap (s : Window ℂ T) : X →ₗ[ℂ] Window X T where
  toFun := tensorTime s
  map_add' := by
    intro x y
    ext t
    exact smul_add _ _ _
  map_smul' := by
    intro c x
    ext t
    exact smul_comm (s t) c x

def signal (s : Window ℂ T) : X →L[ℂ] Window X T :=
  (signalMap s).mkContinuous ‖s‖ (tensor_norm s)

set_option maxHeartbeats 800000 in
theorem signal_norm (s : Window ℂ T) : ‖signal (X:=X) s‖ ≤ ‖s‖ :=
  (signal (X := X) s).opNorm_le_bound (norm_nonneg s) (tensor_norm (X := X) s)

def sampleMap (P : Window X T →L[ℂ] ℂ) :
    Window ℂ T →ₗ[ℂ] (X →L[ℂ] ℂ) where
  toFun s := P.comp (signal s)
  map_add' := by
    intro s t
    ext1 x
    have e : tensorTime (s+t) x = tensorTime s x + tensorTime t x := by
      ext y
      exact add_smul _ _ _
    change P (tensorTime (s+t) x) = P (tensorTime s x) + P (tensorTime t x)
    rw [e,map_add]
  map_smul' := by
    intro c s
    ext1 x
    have e : tensorTime (c • s) x = c • tensorTime s x := by
      ext y
      change (c*s y) • x = c • s y • x
      exact mul_smul _ _ _
    change P (tensorTime (c • s) x) = c • P (tensorTime s x)
    rw [e,map_smul]

theorem sample_bound (P : Window X T →L[ℂ] ℂ) (s : Window ℂ T) :
    ‖sampleMap P s‖ ≤ ‖P‖*‖s‖ :=
  (P.opNorm_comp_le (signal s)).trans
    (mul_le_mul_of_nonneg_left (signal_norm s) P.opNorm_nonneg)

def sample (P : Window X T →L[ℂ] ℂ) : Window ℂ T →L[ℂ] (X →L[ℂ] ℂ) :=
  (sampleMap P).mkContinuous ‖P‖ (sample_bound P)

def laplace (P : Window X T →L[ℂ] ℂ) (z : ℂ) := sample P (oscillation T z)

theorem laplace_entire (P : Window X T →L[ℂ] ℂ) : Differentiable ℂ (laplace P) :=
  (sample P).differentiable.comp (oscillation_entire T)

theorem laplace_type (P : Window X T →L[ℂ] ℂ) (z : ℂ) :
    ‖laplace P z‖ ≤ ‖P‖*Real.exp (T*|z.im|) :=
  (sample_bound P _).trans (mul_le_mul_of_nonneg_left (oscillation_type T z) P.opNorm_nonneg)

theorem laplace_equation (hG : SymmetricCore G κ) {P : Window X T →L[ℂ] ℂ}
    {h : X →L[ℂ] ℂ} (hp : ∀ F x, TracePair G T F x → P F = h x)
    (z : ℂ) (hxy : G x y) : laplace P z (y-z^2 • x) = I*z*h x := by
  change P (tensorTime (oscillation T z) (y-z^2 • x)) = _
  rw [hp _ _ (separated_trace hG hxy z T),map_smul,smul_eq_mul]

#print axioms signal_norm
#print axioms sample_bound
#print axioms laplace_entire
#print axioms laplace_type
#print axioms laplace_equation
end Helmholtz.WaveWindow.Control
end
