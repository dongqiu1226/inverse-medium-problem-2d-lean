import Helmholtz.GrafTransfer

/- Paper Lemma 3.2, lines 627–662. Classification C.
The cutoff, interior Laplacian lift and spatial measures are fixed. The
resolvent, medium and incident data may vary after the choice of constants. -/
noncomputable section
namespace Helmholtz.Continuation.GrafDensity
open MeasureTheory Set Metric Helmholtz2D.Radius

def sourceRing : Set ℂ := closedBall (0 : ℂ) 5 \ ball (0 : ℂ) 4
abbrev sourceMeasure := (volume : Measure ℂ).restrict sourceRing
abbrev fieldMeasure := (volume : Measure ℂ).restrict (ball 0 (9/8))
abbrev Sources := Lp ℂ 2 sourceMeasure
abbrev Fields := Lp ℂ 2 fieldMeasure

local instance finiteRing : IsFiniteMeasure sourceMeasure := by
  constructor
  rw [sourceMeasure, Measure.restrict_apply_univ]
  exact (measure_mono (show sourceRing ⊆ closedBall (0 : ℂ) 5 from diff_subset)).trans_lt
    (isCompact_closedBall _ _).measure_lt_top

local instance finiteDisk : IsFiniteMeasure fieldMeasure := by
  constructor
  rw [fieldMeasure, Measure.restrict_apply_univ]
  exact (measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall _ _).measure_lt_top

/-- Paper 637–643, C. Annular support follows from the measure restriction. -/
theorem ring_support : ∀ᵐ y ∂sourceMeasure, 4 ≤ ‖y‖ ∧ ‖y‖ ≤ 5 := by
  have hm : MeasurableSet sourceRing := measurableSet_closedBall.diff measurableSet_ball
  filter_upwards [ae_restrict_mem hm] with y hy
  have h₁ := hy.1
  have h₂ := hy.2
  simpa only [mem_closedBall, mem_ball, dist_zero_right, not_lt] using And.intro h₂ h₁

/-- Paper 643–650, C. No regularity of the Hankel function at zero is needed. -/
theorem radial_measurable {H : ℝ → ℕ → ℂ} {k : ℝ} (hk : 0 < k)
    (hc : ∀ j, ContinuousOn (fun t => H t j) (Ioi 0)) (j : ℕ) :
    AEStronglyMeasurable (fun y : ℂ => H (k*‖y‖) j) sourceMeasure := by
  have h : Continuous (fun y : ℂ => H (max (4*k) (k*‖y‖)) j) := by
    apply (hc j).comp_continuous (show Continuous (fun y : ℂ => max (4*k) (k*‖y‖)) by fun_prop)
    intro y
    exact lt_of_lt_of_le (by positivity : 0 < 4*k) (le_max_left _ _)
  refine h.aestronglyMeasurable.congr ?_
  filter_upwards [ring_support] with y hy
  rw [max_eq_right (show 4*k ≤ k*‖y‖ by
    rw [mul_comm 4]; exact mul_le_mul_of_nonneg_left hy.1 hk.le)]

/-- Paper Lemma 3.2, lines 627–662. Classification C.
The bound holds for the same g simultaneously in the two inequalities.
The universal data include all K, k, all admissible multipliers M and N
and all resolvents satisfying the indicated operator norm inequality. -/
theorem uniform_graf_cost {W Z B : Type*}
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup B]
    (P Q : W →L[ℂ] Sources) (L : (Fields × Fields) →L[ℂ] Z)
    {H : ℝ → ℕ → ℂ} {α K₀ C A Cᵣ Cₙ : ℝ}
    (ha : 0 < α) (hK₀ : 0 < K₀) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hCr : 0 ≤ Cᵣ) (hCn : 0 ≤ Cₙ)
    (hc : ∀ j, ContinuousOn (fun t => H t j) (Ioi 0))
    (data : ∀ k : ℝ, α*K₀ ≤ k → HankelData H k C ∧ PolarGraf H k) :
    ∃ D c : ℝ, 0 < D ∧ 0 < c ∧
      ∀ K k : ℝ, K₀ ≤ K → α*K ≤ k → k ≤ K →
      ∀ R : Fields →ₗ[ℂ] Fields, (∀ x, k * ‖R x‖ ≤ Cᵣ * ‖x‖) →
      ∀ M N : Fields →L[ℂ] Fields, ‖M‖ ≤ Cₙ → ‖N‖ ≤ Cₙ →
      ∀ (u : W) (h : B) (v : Fields), ‖u‖ ≤ A*(1+k)^3*‖h‖ →
      (∀ᵐ x ∂fieldMeasure, v x =
        ∫ y, (outgoingFactor * H (k*‖x-y‖) 0) * cutoffSource P Q u y ∂sourceMeasure) →
      ∀ m : ℕ, 1 ≤ (m : ℝ) → 16*K ≤ (m : ℝ) →
      ∃ g : Density, ‖g‖ ≤ D * Real.exp (D * price K m) * ‖h‖ ∧
        ‖transfer k R M N L v - transfer k R M N L (herglotz fieldMeasure k g)‖ ≤
          D * Real.exp (-(c * m)) * ‖h‖ := by
  let a := (2*‖P‖+‖Q‖)*A
  let b := max (2*C*Real.sqrt (sourceMeasure.real univ))
      (2*Real.sqrt (sourceMeasure.real univ)*Real.sqrt (fieldMeasure.real univ))
  let l := ‖L‖*(1+Cₙ)*(1+Cᵣ*Cₙ)
  have h₁ : 0 ≤ a := by unfold a; positivity
  have h₂ : 0 ≤ b := by unfold b; positivity
  have h₃ : 0 ≤ l := by unfold l; positivity
  refine ⟨grafConstant α a b C l, grafDecay, (grafConstant_bounds h₁ h₂).1, grafDecay_pos, ?_⟩
  intro K k hK hk hkK R hR M N hM hN u h v hu hv
  have hK' := hK₀.trans_le hK
  have hk' := (mul_pos ha hK').trans_le hk
  obtain ⟨hh, hg⟩ := data k ((mul_le_mul_of_nonneg_left hK ha.le).trans hk)
  have disk : ∀ᵐ x ∂fieldMeasure, ‖x‖ ≤ 9/8 := by
    have hb : MeasurableSet (ball (0 : ℂ) (9/8)) := measurableSet_ball
    filter_upwards [ae_restrict_mem hb] with x hx
    simpa only [dist_zero_right] using (mem_ball.mp hx).le
  let modes := fourierModes (cutoffSource P Q u) v hh hk' hC hg ring_support disk
    (radial_measurable hk' hc) hv
  have hl : ‖L‖*(1+‖N‖)*(1+Cᵣ*‖M‖) ≤ l := by
    unfold l
    gcongr
  have e := graf_approximation (cutoffSource P Q u) h v (transfer k R M N L v)
    (transfer k R M N L) (herglotz fieldMeasure k)
    (fun g => transfer k R M N L (herglotz fieldMeasure k g))
    (A := a) (P := b) (L := l) ha hK' hk hkK h₁ h₂ hC h₃ hh
    ((source_estimate P Q u hu).trans (le_of_eq (by unfold a; ring))) rfl
    (fun _ => rfl)
    (fun g => (transfer_bound k R M N L hk'.le hCr hR v (herglotz fieldMeasure k g)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl (by positivity)) (norm_nonneg _)))
    (fun m _ _ => modes.truncation (by norm_num) hC (le_max_left _ _) (le_max_right _ _)
      hh ha hK' hk m)
  exact e.2.2

#print axioms ring_support
#print axioms radial_measurable
#print axioms uniform_graf_cost
end Helmholtz.Continuation.GrafDensity
end
