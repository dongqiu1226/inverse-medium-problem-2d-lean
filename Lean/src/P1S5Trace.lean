import P1S5InteriorRows
import Helmholtz.P1S5Closure

/-!
Class C. Lemma 5.5, source/main.tex 1667–1672.
Only a time bound, not continuity of ray traces in the parameter,
is used for the unweighted factor in the compactness argument.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Prior MeasureTheory Set Metric
set_option maxHeartbeats 1000000

theorem finite_incoming (b : ℝ) : IsFiniteMeasure (incomingMeasure b) := by
  have hs : incomingWindow b ⊆ Icc 0 (2*Real.pi*b) ×ˢ Icc (-1) 1 :=
    prod_mono Ico_subset_Icc_self Ioo_subset_Icc_self
  exact isFiniteMeasure_restrict.mpr
    (lt_of_le_of_lt (measure_mono hs) (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne

theorem uniform_trace {S : Set Medium} (hs : SimpleFamily S) (hne : S.Nonempty)
    {b r T : ℝ} {u : Rays} {τ : ExitTimes} {J : Medium → Contrast → InData b}
    (ht : ∀ a, TestRays r (media hs a) b u τ J) (hT : 0 ≤ T)
    (hu : ∀ a, ∀ᵐ q ∂incomingMeasure b, τ (media hs a) q ≤ T)
    (i : Test r) : ∃ K : ℝ, 0 ≤ K ∧ ∀ a, ‖J (media hs a) i.val‖ ≤ K := by
  obtain ⟨f,hf,hk,h₁,h₂⟩ := i.property
  obtain ⟨M,hM⟩ := (show IsCompact (tsupport f) from hk).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  obtain ⟨c,hc,_,hm⟩ := uniform_positive hs hne
  let : IsFiniteMeasure (incomingMeasure b) := finite_incoming _
  let C := |M|/c
  have hC : 0 ≤ C := by unfold C; positivity
  have hmem : MemLp (fun _ : ℝ × ℝ => C*T) 2 (incomingMeasure b) := memLp_const _
  refine ⟨‖hmem.toLp _‖,norm_nonneg _,?_⟩
  intro a
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [ht a i f hf hk h₁ h₂,hu a,hmem.coeFn_toLp] with q hq hq' he
  rw [he,hq.2,Real.norm_of_nonneg (mul_nonneg hC hT)]
  let t := τ (media hs a) q
  rcases le_or_gt 0 t with h|h
  · have h' : (volume.restrict (Icc 0 t)).real univ = t := by
      rw [Measure.real,Measure.restrict_apply_univ]
      exact (Real.volume_real_Icc_of_le h).trans (sub_zero _)
    refine (norm_integral_le_of_norm_le_const (C:=C) ?_).trans ?_
    · filter_upwards with x
      let y := (u (media hs a) q x).1
      change ‖f y / (media hs a).n y‖ ≤ _
      rw [norm_div,Real.norm_of_nonneg ((media hs a).pos _).le]
      refine div_le_div₀ (abs_nonneg M) ?_ hc (hm a y)
      by_cases hy : f y = 0
      · rw [hy,norm_zero]; exact abs_nonneg _
      exact (hM y (subset_tsupport f hy)).trans (le_abs_self _)
    rw [h']
    exact mul_le_mul_of_nonneg_left hq' hC
  rw [Icc_eq_empty_of_lt h,setIntegral_empty,norm_zero]
  exact mul_nonneg hC hT

#print axioms finite_incoming
#print axioms uniform_trace
end Helmholtz.Interfaces.RayForms
end
