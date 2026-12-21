import NextA2Bessel
import ShellDirections

/-! The derivative of the inverse Fourier phase is controlled by
the angular momentum ‖2πξ‖. Its increment is bounded by interpolating
the Lipschitz estimate and the constant bound on the unit circle. -/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.SobolevJet
open Set Filter MeasureTheory
open Helmholtz.Nontrapping.EscapeGraph
open scoped Topology Real ContDiff

variable {a : ℝ}

def generator (ξ : Plane) : Plane →L[ℝ] ℂ :=
  Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ (scaled 1 ξ)))

theorem generator_apply (ξ v : Plane) :
    generator ξ v = Complex.I * (inner ℝ (scaled 1 ξ) v : ℂ) := rfl

theorem generator_cont : Continuous generator := by
  have h : Continuous (fun ξ : Plane => innerSL ℝ (scaled 1 ξ)) :=
    (innerSL ℝ).continuous.comp (show Continuous (scaled 1) by unfold scaled; fun_prop)
  exact (continuous_const (y:=Complex.I)).smul
    ((continuous_const (y:=Complex.ofRealCLM)).clm_comp h)

theorem generator_norm (ξ : Plane) : ‖generator ξ‖ ≤ ‖scaled 1 ξ‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  rw [generator_apply,norm_mul,Complex.norm_I,one_mul,Complex.norm_real]
  exact norm_inner_le_norm _ _

theorem phase_eq (ξ x : Plane) : posPhase x ξ = Complex.exp (generator ξ x) := by
  rw [generator_apply,scaled,real_inner_smul_left,real_inner_comm,mul_one,mul_comm Complex.I]
  <;> rfl

theorem phase_lip (ξ x y : Plane) :
    ‖posPhase x ξ - posPhase y ξ‖ ≤ ‖scaled 1 ξ‖*‖x-y‖ := by
  have he : posPhase x ξ - posPhase y ξ =
      (Complex.exp (Complex.I*(inner ℝ (scaled 1 ξ) (x-y):ℂ))-1) * posPhase y ξ := by
    rw [← generator_apply,phase_eq ξ x,phase_eq ξ y,sub_mul,one_mul,← Complex.exp_add,
      map_sub,sub_add_cancel]
  rw [he,norm_mul,phase_norm,mul_one]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (norm_inner_le_norm _ _)

theorem phase_increment (ha : 0 < a) (hu : a ≤ 1) (x y ξ : Plane) :
    ‖posPhase x ξ - posPhase y ξ‖ ≤ 2*(bracket ξ)^a*‖x-y‖^a := by
  let q := bracket ξ*‖x-y‖
  have hp := positive ξ
  have hq : 0 ≤ q := mul_nonneg hp.le (norm_nonneg _)
  rw [mul_assoc,← Real.mul_rpow hp.le (norm_nonneg _)]
  change _ ≤ 2*q^a
  rcases le_total q 1 with h|h
  · have he : q ≤ q^a := by
      rcases hq.eq_or_lt with hz|hz
      · exact hz.symm.trans_le (Real.rpow_nonneg hq _)
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hz h hu
    have hb := (phase_lip ξ x y).trans
      (mul_le_mul_of_nonneg_right (bracket_dominates ξ) (norm_nonneg _))
    exact (hb.trans he).trans (by linarith)
  refine (norm_sub_le _ _).trans ?_
  rw [phase_norm,phase_norm]
  linarith [Real.one_le_rpow h ha.le]

def changeMap (g : Signal) (x ξ : Plane) : Plane →L[ℝ] ℂ :=
  g ξ • (posPhase x ξ • generator ξ)

theorem change_meas (g : Signal) (x : Plane) :
    AEStronglyMeasurable (changeMap g x) volume :=
  (Lp.memLp g).aestronglyMeasurable.smul ((phase_cont x).smul generator_cont).aestronglyMeasurable

theorem change_deriv (g : Signal) (x ξ : Plane) :
    HasFDerivAt (fun y => posPhase y ξ * g ξ) (changeMap g x ξ) x := by
  have hd : HasFDerivAt (fun y => posPhase y ξ) (posPhase x ξ • generator ξ) x := by
    simp_rw [phase_eq]
    exact (generator ξ).hasFDerivAt.cexp
  simpa only [changeMap,Pi.smul_def,smul_eq_mul,mul_comm] using hd.const_smul (g ξ)

theorem change_bound (g : Signal) (x ξ : Plane) :
    ‖changeMap g x ξ‖ ≤ ‖scaled 1 ξ‖*‖g ξ‖ := by
  rw [changeMap,norm_smul,norm_smul,phase_norm,one_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (generator_norm ξ) (norm_nonneg _)

theorem change_diff (ha : 0 < a) (hu : a ≤ 1) (g : Signal) (x y ξ : Plane) :
    ‖changeMap g x ξ - changeMap g y ξ‖ ≤
      (2*‖x-y‖^a)*(bracket ξ^(1+a)*‖g ξ‖) := by
  have hp := positive ξ
  have he : changeMap g x ξ - changeMap g y ξ =
      g ξ • ((posPhase x ξ - posPhase y ξ) • generator ξ) := by
    ext v : 1
    simp only [changeMap, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, sub_mul, mul_sub]
  rw [he,norm_smul,norm_smul]
  calc
    _ ≤ ‖g ξ‖*(2*(bracket ξ)^a*‖x-y‖^a*bracket ξ) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (phase_increment ha hu x y ξ) ((generator_norm ξ).trans (bracket_dominates ξ))
          (norm_nonneg _) (by positivity)) (norm_nonneg _)
    _ = _ := by rw [Real.rpow_add hp,Real.rpow_one];ring

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.SobolevJet
end
