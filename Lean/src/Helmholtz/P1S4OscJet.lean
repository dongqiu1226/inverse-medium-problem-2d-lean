import Helmholtz.P1S4ModeBound

/-! Lemma 4.2, lines 895–898, C. Arbitrary derivatives of the
Fourier oscillation and of affine slices in the position variable. -/
noncomputable section
open Set Filter Topology Metric Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Mode
open scoped Real ContDiff
namespace Helmholtz.P1S4Rows

theorem affine_budget {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {L : E →L[ℝ] F} {D : ℝ}
    (hg : ∀ x, HasFDerivAt g L x) (hd : ‖L‖ ≤ D)
    (x : E) (i : ℕ) (hi : 1 ≤ i) : ‖iteratedFDeriv ℝ i g x‖ ≤ D^i := by
  have hp := (norm_nonneg _).trans hd
  rcases i with _|j
  · omega
  rw [← norm_iteratedFDeriv_fderiv,show fderiv ℝ g = fun _ => L from funext fun z => (hg z).fderiv]
  rcases j with _|j
  · rw [norm_iteratedFDeriv_zero]
    simpa using hd
  · rw [iteratedFDeriv_succ_const]
    simp only [Pi.zero_apply,norm_zero]
    positivity

def wave (t : ℝ) := Complex.exp (↑t * Complex.I)

theorem wave_derivative : deriv wave = fun t => wave t * Complex.I := by
  ext t : 1
  have he := ((Complex.ofRealCLM.hasDerivAt (x:=t)).mul_const Complex.I).cexp
  unfold wave
  simpa [Complex.ofRealCLM_apply] using he.deriv

theorem wave_norm (n : ℕ) (t : ℝ) : ‖iteratedFDeriv ℝ n wave t‖ = 1 := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  induction n with
  | zero => simp [wave,Complex.norm_exp_ofReal_mul_I]
  | succ n ih =>
    rw [iteratedDeriv_succ',wave_derivative,iteratedDeriv_mul_const_field,norm_mul,ih,
      Complex.norm_I,one_mul]

theorem oscillation (n : ℕ) (x ξ : Plane) :
    ‖iteratedFDeriv ℝ n (fun z => mode z ξ) x‖ ≤
      (n.factorial:ℝ)*(2*π*‖ξ‖)^n := by
  let L : Plane →L[ℝ] ℝ := (2*π) • innerSL ℝ ξ
  have he : (fun z => mode z ξ) = wave ∘ L := by
    ext z : 1
    simp only [mode_eq,Function.comp_apply,wave,L,smul_apply,
      smul_eq_mul,innerSL_apply_apply,real_inner_comm z]
  have hl : ‖L‖ ≤ 2*π*‖ξ‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    simp only [L,smul_apply,smul_eq_mul,innerSL_apply_apply]
    rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*π),mul_assoc (2*π) ‖ξ‖]
    exact mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜:=ℝ) ξ v) (by positivity)
  have hc : ContDiff ℝ n wave := by
    exact (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  rw [he]
  have h := norm_iteratedFDeriv_comp_le hc L.contDiff (n:=n) le_rfl x
    (C:=1) (fun j _ => (wave_norm j _).le)
    (fun j hj _ => affine_budget (fun _ => L.hasFDerivAt) hl x j hj)
  simpa only [mul_one] using h

#print axioms affine_budget
#print axioms wave_derivative
#print axioms wave_norm
#print axioms oscillation
end Helmholtz.P1S4Rows
end
