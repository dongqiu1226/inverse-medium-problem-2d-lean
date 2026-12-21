import CnArcUnique

/-!
Lemma 2.1. Companion C¹,¹ uniqueness on the same closed intervals as the Sobolev result. No assumption of uniqueness or reversibility of a preselected flow is needed.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff ComplexConjugate
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Trace

open Coarse

variable {m : Fn} {C T : ℝ} {X P Y Q : ℝ → Plane}

theorem classical_contdiff (hm : Coefficient m C) : ContDiff ℝ 1 m := by
  apply contDiff_one_iff_fderiv.mpr
  refine ⟨hm.diff,?_⟩
  apply Metric.continuous_iff.mpr
  intro p ε hε
  have hC := hm.cp
  refine ⟨ε/C,by positivity,?_⟩
  intro q hq
  rw [dist_eq_norm] at hq ⊢
  exact (hm.lip q p).trans_lt ((lt_div_iff₀' hC).mp hq)

theorem difference_C11 (hm : Coefficient m C) (hx : Curve m T X P)
    (hy : Curve m T Y Q) (h₀ : X 0 = Y 0) (h₁ : P 0 = Q 0)
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    distance X P Y Q s ≤ (0:ℝ) +
      ∫ t in (0:ℝ)..s, (speedCost C+(C^2+C^4)) * distance X P Y Q t := by
  have hd := classical_contdiff hm
  have hC := of_coefficient hm
  have hv := (speed_cont hC hd hy).sub (speed_cont hC hd hx)
  have hf := force_cont hC hd
  have hu := (hf.comp hy.xcont).sub (hf.comp hx.xcont)
  have hc : Continuous (distance X P Y Q) :=
    (hy.xcont.sub hx.xcont).norm.add (hy.pcont.sub hx.pcont).norm
  have he : Continuous (fun t ↦ (speedCost C+(C^2+C^4))*distance X P Y Q t) :=
    continuous_const.mul hc
  have hj : Icc (0:ℝ) s ⊆ Icc 0 T := Icc_subset_Icc le_rfl hs.2
  have hₓ := norm_change hs.1 h₀ hv (fun t ht ↦ (hy.dx _ (hj ht)).sub (hx.dx _ (hj ht)))
  have hₚ := norm_change hs.1 h₁ hu (fun t ht ↦ (hy.dp _ (hj ht)).sub (hx.dp _ (hj ht)))
  apply (add_le_add hₓ hₚ).trans
  have hi := hv.norm.intervalIntegrable (μ := volume) 0 s
  have hk := hu.norm.intervalIntegrable (μ := volume) 0 s
  rw [zero_add,← intervalIntegral.integral_add hi hk]
  refine intervalIntegral.integral_mono_on hs.1 (hi.add hk) (he.intervalIntegrable _ _) ?_
  intro t ht
  have hp : ‖P t‖ ≤ C+1 := by nlinarith [(hx.mass _ (hj ht)).trans_le (hm.upper _),hm.one]
  apply (add_le_add (velocity_change hC hd (X t) (Y t) (P t) (Q t) hp)
    (hm.force_lip (Y t) (X t))).trans
  unfold distance
  nlinarith only [mul_nonneg (show 0 ≤ C^2+C^4 by positivity) (norm_nonneg (Q t-P t))]

theorem classical_unit_unique (hm : Coefficient m C) : UniqueArc m := by
  intro T hT X P Y Q hx hy h₀ h₁ t ht
  have hB := of_coefficient hm
  have hd := classical_contdiff hm
  obtain ⟨X',P',xh,he⟩ := hx.lift hT hB hd
  obtain ⟨Y',Q',yh,hf⟩ := hy.lift hT hB hd
  have hz : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT⟩
  have hp : X' 0=Y' 0 := (he 0 hz).1.trans (h₀.trans (hf 0 hz).1.symm)
  have hq : P' 0=Q' 0 := (he 0 hz).2.trans (h₁.trans (hf 0 hz).2.symm)
  have hc : Continuous (distance X' P' Y' Q') :=
    (yh.xcont.sub xh.xcont).norm.add (yh.pcont.sub xh.pcont).norm
  have hC := hm.cp
  have hi : 0 ≤ speedCost C+(C^2+C^4) := by unfold speedCost; positivity
  have hb : Continuous (fun _ : ℝ ↦ speedCost C+(C^2+C^4)) := continuous_const
  have ha := gronwall ht.1 hb hc
    (fun s _ ↦ hi) (fun s hs ↦ difference_C11 hm xh yh hp hq ⟨hs.1,hs.2.trans ht.2⟩)
  rw [zero_mul] at ha
  have hxy := dist_zero ha
  rw [(he t ht).1,(he t ht).2,(hf t ht).1,(hf t ht).2] at hxy
  exact hxy

#print axioms classical_contdiff
#print axioms difference_C11
#print axioms classical_unit_unique

end Helmholtz.Concentration.Shortening.Rounding.Trace
end
