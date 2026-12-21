import WaLaplace

/-! Paper Lemma 3.1, lines 615–619. The cancellation uses the exact sign of
the complex forcing. The resulting linear growth in |z| leaves precisely
two powers for the interior elliptic estimate. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate RealInnerProductSpace
namespace Helmholtz.WaveWindow.Control

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [InnerProductSpace ℝ X] [IsScalarTower ℝ ℂ X]   [CompleteSpace X]
variable {G : Relation X} {κ T : ℝ} {F W : Window X T} {x y : X}
open Complex (I)

def correct (h : X →L[ℂ] ℂ) (P : Window X T →L[ℂ] ℂ) (z : ℂ) :=
  h - (I*z) • laplace P z

theorem correct_entire (h : X →L[ℂ] ℂ) (P : Window X T →L[ℂ] ℂ) :
    Differentiable ℂ (correct h P) :=
  (differentiable_const h).sub (((differentiable_const Complex.I).mul differentiable_id).smul
    (laplace_entire P))

theorem correct_zero (h : X →L[ℂ] ℂ) (P : Window X T →L[ℂ] ℂ) :
    correct h P 0 = h := by
  ext1 x
  simp [correct]

theorem correct_kernel (hG : SymmetricCore G κ) {P : Window X T →L[ℂ] ℂ}
    {h : X →L[ℂ] ℂ} (hp : ∀ F x, TracePair G T F x → P F = h x)
    (z : ℂ) (hxy : G x y) (hy : h y = 0) : correct h P z (y-z^2 • x) = 0 := by
  rw [correct,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    laplace_equation hG hp z hxy,map_sub,map_smul,hy,smul_eq_mul,smul_eq_mul]
  rw [show I*z*(I*z*h x) = Complex.I^2*z^2*h x by ring,Complex.I_sq]
  ring

theorem correct_type {P : Window X T →L[ℂ] ℂ} {h : X →L[ℂ] ℂ}
    (ht : 0 < T) (hp : ‖P‖ ≤ 4*T*‖h‖) (z : ℂ) :
    ‖correct h P z‖ ≤ (1+4*T)*(1+‖z‖)*Real.exp (T*|z.im|)*‖h‖ := by
  have he : 1 ≤ Real.exp (T*|z.im|) :=
    Real.one_le_exp (mul_nonneg ht.le (abs_nonneg _))
  have hv := (laplace_type P z).trans (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le)
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_mul,Complex.norm_I,one_mul]
  have h₁ := mul_le_mul_of_nonneg_right he (norm_nonneg h)
  have h₂ := mul_le_mul_of_nonneg_left hv (norm_nonneg z)
  linarith [show 0 ≤ ‖z‖*Real.exp (T*|z.im|)*‖h‖ by positivity,
    show 0 ≤ T*Real.exp (T*|z.im|)*‖h‖ by positivity]

theorem dual_entire (hG : SymmetricCore G κ) (ho : Observable G T) (ht : 0 < T)
    (h : X →L[ℂ] ℂ) (hh : ∀ x y, G x y → h y = 0) :
    ∃ U : ℂ → (X →L[ℂ] ℂ), Differentiable ℂ U ∧ U 0 = h ∧
      ∀ z : ℂ, (∀ x y, G x y → U z (y-z^2 • x) = 0) ∧
        ‖U z‖ ≤ (1+4*T)*(1+‖z‖)*Real.exp (T*|z.im|)*‖h‖ := by
  obtain ⟨P,hp,hf⟩ := dual_control hG ho ht h
  exact ⟨correct h P,correct_entire _ _,correct_zero _ _,fun z ↦
    ⟨fun x y hxy ↦ correct_kernel hG hf z hxy (hh x y hxy),correct_type ht hp z⟩⟩

#print axioms correct_entire
#print axioms correct_zero
#print axioms correct_kernel
#print axioms correct_type
#print axioms dual_entire
end Helmholtz.WaveWindow.Control
end
