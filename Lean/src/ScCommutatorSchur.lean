import ScKernelBudget

/-!
Lemma 4.2, equation (823). The Taylor term costs
(2πh)²/h, the slope differences cost 2πh, and the
remaining coefficients cost h. The common rough loss
h^(-39/40) leaves exactly h^(1/40).
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial


def commCost (C D : ℝ) := ((2*Real.pi)^2 + 2*(2*Real.pi+2)+1)*C*(8*D)

variable {h C D : ℝ} {a : Phase → ℝ} {u w : Plane → ℝ}

theorem comm_positive (hc : 0 < C) (hd : 0 < D) : 0 < commCost C D := by
  unfold commCost
  positivity

theorem correction_bound (hh : 0 < h) (hc : 0 < C)
    (hb : DivergenceBounds u w h C) (ha : KernelBudget a D) (x y : Plane) :
    ‖correctionKernel h u w a x y‖ ≤
      commCost C D*micro h*diagonalTail (phaseScale h) x y := by
  have he := shifted_cost hh hc ha.lap x y (by decide : (2:ℕ) ≤ 2) (hb.remainder x y)
  have h₁ := component_correction hh hc hb ha x y
  have h₂ := plain_cost hh ha.base x y (hb.potential x y)
  have hp : 0 ≤ h⁻¹ := by positivity
  unfold correctionKernel
  rw [Fin.sum_univ_two,mul_assoc (Complex.I/(h:ℂ)),mul_assoc (Complex.I*(h:ℂ))]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add le_rfl (norm_add_le _ _)) le_rfl).trans ?_
  rw [norm_mul (Complex.I/(h:ℂ)),norm_div,Complex.norm_I,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hh,one_div,norm_mul (Complex.I*(h:ℂ)),
    norm_mul Complex.I,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left he hp)
    (add_le_add (h₁ 0) (h₁ 1))) (mul_le_mul_of_nonneg_left h₂ hh.le)).trans_eq ?_
  rw [← gain_identity hh]
  unfold commCost baseCost phaseScale
  field_simp [hh.ne'] <;> ring

theorem commutator_kernel_bound (hh : 0 < h) (hc : 0 < C)
    (hb : DivergenceBounds u w h C) (ha : Regular a) (hd : KernelBudget a D)
    (x y : Plane) :
    ‖commKernel h u w a x y - leadingKernel h u a x y‖ ≤
      commCost C D*micro h*diagonalTail (phaseScale h) x y := by
  rw [commutator_expansion hh ha]
  exact correction_bound hh hc hb hd x y

theorem commutator_schur {W : ℝ} (hw : 0 < W)
    (ht : ∀ x : Plane, Integrable (fun y ↦ radialTail (dist x y)) ∧
      (∫ y, radialTail (dist x y)) ≤ W)
    (hh : 0 < h) (hs : phaseScale h ≤ 1) (hc : 0 < C) (hD : 0 < D)
    (hb : DivergenceBounds u w h C) (ha : Regular a) (hd : KernelBudget a D)
    {J L : Op} (hj : kernelAction J (commKernel h u w a))
    (hl : kernelAction L (leadingKernel h u a))
    (hj' : Measurable (Function.uncurry (commKernel h u w a)))
    (hl' : Measurable (Function.uncurry (leadingKernel h u a))) :
    ‖J-L‖ ≤ commCost C D * W * micro h := by
  have hp : 0 < micro h := by unfold micro; positivity
  rw [mul_right_comm]
  exact diag_schur (phase_scale_pos hh) hs hw ht (mul_pos (comm_positive hc hD) hp)
    (subtract_kernel hj hl) (hj'.sub hl') (commutator_kernel_bound hh hc hb ha hd)

#print axioms comm_positive
#print axioms correction_bound
#print axioms commutator_kernel_bound
#print axioms commutator_schur

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
