import HourEDyadic

/-! Assemble the estimates of the two kernels for the finite difference
cutoff. Replacing R by R/j never increases the envelope, including
when R/j is less than one. -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open MeasureTheory Set Filter Metric FourierTransform
open scoped Real ContDiff
set_option maxHeartbeats 2800000

variable {d l : ℕ} {C R : ℝ} {F : SpectrumE}

theorem modulusE_homogeneous : HomogeneousE modulusE 1 := by
  have hc : Continuous modulusE := by unfold modulusE; fun_prop
  refine ⟨hc.measurable,?_,?_,2*π,by positivity,?_⟩
  · intro ξ hξ
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp ξ
      (contDiffAt_const.mul (contDiffAt_norm ℝ hξ))
  · intro r hr ξ
    rw [pow_one,modulusE,modulusE,norm_smul,Real.norm_of_nonneg hr.le,Complex.real_smul]
    push_cast
    ring
  intro ξ hξ
  rw [modulusE,Complex.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) hξ

theorem lSymbolE_homogeneous (j : Fin 2) : HomogeneousE (lSymbolE j) 0 := by
  have hm : Measurable (lSymbolE j) := by unfold lSymbolE dirFactor; dsimp; fun_prop
  refine ⟨hm,?_,?_,1,zero_le_one,fun ξ _ => lSymbolE_bound j ξ⟩
  · intro ξ hξ
    have hc : ContDiff ℝ ∞ (fun x : Plane => x j) := by fun_prop
    have h : ContDiffAt ℝ ∞ (fun x : Plane => x j/‖x‖) ξ :=
      hc.contDiffAt.div (contDiffAt_norm ℝ hξ) (norm_ne_zero_iff.mpr hξ)
    exact contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp ξ h)
  intro r hr ξ
  rw [pow_zero,one_smul]
  change -Complex.I * (((r • ξ) j / ‖r • ξ‖ : ℝ):ℂ) =
    -Complex.I * ((ξ j / ‖ξ‖ : ℝ):ℂ)
  rw [PiLp.smul_apply,smul_eq_mul,norm_smul,Real.norm_of_nonneg hr.le,
    mul_div_mul_left _ _ hr.ne']

def majorE (d : ℕ) (R : ℝ) (x : Plane) := (R/(1+R*‖x‖))^(d+2)

theorem majorE_nonneg (d : ℕ) (hr : 0 < R) (x : Plane) : 0 ≤ majorE d R x := by
  unfold majorE
  positivity

theorem majorE_mono (d : ℕ) {r : ℝ} (hr : 0 < r) (hle : r ≤ R) (x : Plane) :
    majorE d r x ≤ majorE d R x := by
  have hp := hr.trans_le hle
  unfold majorE
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem HomogeneousE.finite (h : HomogeneousE F d) : ∃ A : ℝ, 0 < A ∧
    ∀ R : ℝ, 0 < R → ∀ n : ℕ, Integrable (totalE R n*F) ∧
      ∀ x, |inverseE (totalE R n*F) x| ≤ 2^n*A*majorE d R x := by
  obtain ⟨A,hA,hb⟩ := h.decay
  refine ⟨A,hA,?_⟩
  intro R hr
  have aux (n j : ℕ) (hj : 0 < j) :
      Integrable (samplesE R n j*F) ∧
      ∀ x, |inverseE (samplesE R n j*F) x| ≤ 2^n*A*majorE d R x := by
    induction n generalizing j with
    | zero =>
      have ht : (1:ℝ) ≤ j := by exact_mod_cast Nat.succ_le_of_lt hj
      have hp : 0 < R/j := by positivity
      refine ⟨h.int hp,?_⟩
      intro x
      rw [pow_zero,one_mul]
      exact (hb _ hp x).trans (mul_le_mul_of_nonneg_left
        (majorE_mono d hp (div_le_self hr.le ht) x) hA.le)
    | succ n ih =>
      obtain ⟨hi,hx⟩ := ih j hj
      obtain ⟨hi',hy⟩ := ih (j+1) (Nat.succ_pos _)
      rw [samplesE,sub_mul]
      refine ⟨hi.sub hi',?_⟩
      intro x
      rw [inverseE_sub hi hi',pow_succ]
      refine (abs_sub _ _).trans ((add_le_add (hx x) (hy x)).trans_eq ?_)
      ring
  intro n
  induction n with
  | zero =>
    rw [totalE,zero_mul]
    refine ⟨integrable_zero _ _ _,?_⟩
    intro x
    have hx := majorE_nonneg d hr x
    simp only [inverseE,Real.fourierInv_eq_fourier_neg,Real.fourier_eq,Pi.zero_apply,
      smul_zero,integral_zero,Complex.zero_re,abs_zero]
    positivity
  | succ n ih =>
    obtain ⟨hi,hx⟩ := ih
    obtain ⟨hi',hy⟩ := aux n 1 one_pos
    rw [totalE,add_mul]
    refine ⟨hi.add hi',?_⟩
    intro x
    rw [inverseE_add hi hi',pow_succ]
    refine (abs_add_le _ _).trans ((add_le_add (hx x) (hy x)).trans_eq ?_)
    ring

structure BoundsE (l : ℕ) (C : ℝ) : Prop where
  positive : 0 < C
  k : ∀ R : ℝ, 1 ≤ R → ∀ z, |kernelE l R z| ≤ C*kernelEnvelope R ‖z‖
  lrow : ∀ R : ℝ, 1 ≤ R → ∀ z j, |rieszE l R z j| ≤ C*rieszMajorE R z

theorem boundsE (l : ℕ) : ∃ C : ℝ, BoundsE l C := by
  obtain ⟨A,hA,ha⟩ := modulusE_homogeneous.finite
  obtain ⟨B,hB,hb⟩ := (lSymbolE_homogeneous 0).finite
  obtain ⟨D,hD,hd⟩ := (lSymbolE_homogeneous 1).finite
  let C := 2^(l+1)*(A+B+D)
  have hC : 0 < C := by unfold C; positivity
  have hu (X : ℝ) (h : X ≤ A+B+D) : 2^(l+1)*X ≤ C :=
    mul_le_mul_of_nonneg_left h (by positivity)
  refine ⟨C,hC,?_,?_⟩
  · intro R hr z
    have hp := zero_lt_one.trans_le hr
    refine ((ha R hp (l+1)).2 z).trans ?_
    refine (mul_le_mul_of_nonneg_right (hu A (by linarith)) (majorE_nonneg 1 hp z)).trans_eq ?_
    simp [majorE,kernelEnvelope,div_pow]
  intro R hr z j
  have hp := zero_lt_one.trans_le hr
  have he : majorE 0 R z = rieszMajorE R z := by simp [majorE,rieszMajorE,div_pow]
  rw [← he]
  fin_cases j
  · exact ((hb R hp (l+1)).2 z).trans
      (mul_le_mul_of_nonneg_right (hu B (by linarith)) (majorE_nonneg 0 hp z))
  exact ((hd R hp (l+1)).2 z).trans
    (mul_le_mul_of_nonneg_right (hu D (by linarith)) (majorE_nonneg 0 hp z))

end Helmholtz.Simple.Upper
end
