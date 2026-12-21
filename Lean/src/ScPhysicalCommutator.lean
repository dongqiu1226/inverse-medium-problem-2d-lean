import ScHamiltonSymbol

/-!
Lemma 4.2, lines 822–828. Commutator estimate at
the level of actual integral operators. C is chosen
before h, m and the two operators.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial


variable {h D B α : ℝ} {m : Plane → ℝ} {a : Phase → ℝ}

theorem phase_continuous (ha : Regular a) (h : ℝ) :
    Continuous (Function.uncurry (leftPhase h a)) := by
  obtain ⟨hc,hk⟩ := complex_symbol_data ha.smooth ha.compact
  let g := fun q : Phase ↦ (q.1,diagonalScale (phaseScale h) q.1 q.2)
  have hg : Continuous g := continuous_fst.prodMk
    ((continuous_const (y:=(phaseScale h)⁻¹)).smul (continuous_fst.sub continuous_snd))
  have hr := (row_joint hc.continuous hk).comp hg
  exact (continuous_const (y:=(((phaseScale h)^2:ℝ):ℂ)⁻¹)).mul hr

theorem correction_continuous (ha : Regular a)
    {u w : Plane → ℝ} (hu : ContDiff ℝ ∞ u) (hw : Continuous w) (h : ℝ) :
    Continuous (Function.uncurry (correctionKernel h u w a)) := by
  have ht : Continuous (Function.uncurry (taylorValue u)) :=
    ((hu.continuous.comp continuous_fst).sub (hu.continuous.comp continuous_snd)).sub
      (((hu.continuous_fderiv (by simp)).comp continuous_fst).clm_apply
        (continuous_fst.sub continuous_snd))
  have he (i : Coord) :
      Continuous (fun z : Phase ↦ correctionAt h u a z.1 z.2 i) := by
    have hd : Regular (dxSym a i) := regular_step ha _
    have hdd : Regular (dxSym (dxSym a i) i) := regular_step hd _
    have hv : Continuous (fun x ↦ coefficientSlope u x i) := (axial_step hu i).continuous
    have hl := (Complex.continuous_ofReal.comp ((hv.comp continuous_snd).sub
      (hv.comp continuous_fst))).mul (phase_continuous (regular_momentum ha i) h)
    exact hl.sub (continuous_const.mul
      (((Complex.continuous_ofReal.comp (hu.continuous.comp continuous_fst)).mul
        (phase_continuous hdd h)).add
       ((Complex.continuous_ofReal.comp (hv.comp continuous_fst)).mul
        (phase_continuous hd h))))
  have hf : Continuous (fun z : Phase ↦ ∑ i, correctionAt h u a z.1 z.2 i) :=
    by simp only [Fin.sum_univ_two]; exact (he 0).add (he 1)
  exact (((continuous_const.mul (Complex.continuous_ofReal.comp ht)).mul
    (phase_continuous (regular_lap ha) h)).add hf).sub
    ((continuous_const.mul (Complex.continuous_ofReal.comp
      ((hw.comp continuous_fst).sub (hw.comp continuous_snd)))).mul (phase_continuous ha h))

theorem conjugate_continuous (hm : ContDiff ℝ ∞ m) (hp : ∀ x, 0 < m x) :
    Continuous (conjugatePotential m) := by
  have hu := reciprocal_smooth hm hp
  unfold conjugatePotential
  simp only [Fin.sum_univ_two]
  exact hu.continuous.mul ((axial_step (axial_step hu 0) 0).continuous.add
    (axial_step (axial_step hu 1) 1).continuous)

def residualCost (B D W : ℝ) := commCost (4*B) D * W

theorem physical_remainder {C W : ℝ}
    (hw : 0 < W)
    (ht : ∀ x : Plane, Integrable (fun y ↦ radialTail (dist x y)) ∧
      (∫ y, radialTail (dist x y)) ≤ W)
    (hh : 0 < h) (hs : phaseScale h ≤ 1) (hu : h ≤ 1)
    (ha : Regular a) (hb : KernelBudget a D) (hd : 0 < D)
    (hm : ContDiff ℝ ∞ m) (hp : ∀ x, 0 < m x) (hc : 0 < C)
    (hx : Axial (principalCoeff m) C (roughLoss h))
    (hy : ∀ x, |conjugatePotential m x| ≤ C*roughLoss h)
    {J L : Op} (hj : kernelAction J
      (commKernel h (principalCoeff m) (conjugatePotential m) a))
    (hl : kernelAction L (leftPhase h (hamiltonAction m a))) :
    ‖J-L‖ ≤ residualCost C D W * micro h := by
  have hd' := divergence_bounds hh hu hc hx hy
  have hz : kernelAction (J-L)
      (correctionKernel h (principalCoeff m) (conjugatePotential m) a) := by
    refine equal_kernel (subtract_kernel hj hl) ?_
    intro x y
    rw [← leading_identification hm hp ha,commutator_expansion hh ha]
  have hn : ContDiff ℝ ∞ (principalCoeff m) :=
    contDiff_iff_contDiffAt.mpr (fun x ↦ hm.contDiffAt.inv (hp x).ne')
  have hi := correction_continuous ha hn (conjugate_continuous hm hp) h
  have hm' : 0 < micro h := by unfold micro; positivity
  have hh' : 0 < 4*C := by positivity
  rw [residualCost,mul_right_comm]
  exact diag_schur (phase_scale_pos hh) hs hw ht (mul_pos (comm_positive hh' hd) hm')
    hz hi.measurable (correction_bound hh hh' hd' hb)


theorem uniform_commutator (hα : 0 < α) (hD : 0 < D) (C : ℝ)
    (J₂ : Plane → List Plane → ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ h, 0 < h → h ≤ 1 → phaseScale h ≤ 1 →
      ∀ m : Plane → ℝ, ContDiff ℝ ∞ m → FirstBound m C → (∀ x, α ≤ m x) →
      (∀ v vs x, |along (step m v) vs x| ≤ J₂ v vs * h ^ (-(39/40:ℝ)*(vs.length:ℝ))) →
      ∀ a, Regular a → KernelBudget a D →
      ∀ J L : Op,
        kernelAction J (commKernel h (principalCoeff m) (conjugatePotential m) a) →
        kernelAction L (leftPhase h (hamiltonAction m a)) →
        ‖J-L‖ ≤ K*micro h := by
  obtain ⟨W,hW,hw⟩ := plane_tail
  obtain ⟨A,hA,ha⟩ := axial_from_smoothing C J₂
  let B := 1+α⁻¹
  have hB : 0 < B := by unfold B; positivity
  have hA' : 0 < A := zero_lt_one.trans_le hA
  have hc : 0 < 4*(rootSize B A)^2 := by unfold rootSize; positivity
  refine ⟨residualCost (4*(rootSize B A)^2) D W,
    mul_pos (comm_positive (by positivity) hD) hW,?_⟩
  intro h hh hu hs m hm hf hp hj a hq hd J L hj' hl
  have hp' (x : Plane) := hα.trans_le (hp x)
  have hi (x : Plane) : (m x)⁻¹ ≤ B^2 := by
    have he : α⁻¹ ≤ B := le_add_of_nonneg_left zero_le_one
    have he' : 1 ≤ B := le_add_of_nonneg_right (by positivity)
    have h' := one_div_le_one_div_of_le hα (hp x)
    rw [one_div,one_div] at h'
    exact h'.trans (he.trans (by nlinarith))
  obtain ⟨hx,hy⟩ := principal_control (ha h hh m hm hf hj) hp' hB hA' (rough_lower hh hu) hi
  exact physical_remainder hW hw hh hs hu hq hd hD hm hp' hc hx hy hj' hl

#print axioms phase_continuous
#print axioms correction_continuous
#print axioms conjugate_continuous
#print axioms physical_remainder
#print axioms uniform_commutator

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
