import GeArcJetAverage

/-!
Lemma 5.6, lines 1780–1786 and 1827–1829. Classification C.
Comparison of the two actual parameter integrals. The weights at the
first and second derivative orders stay dominated by the original one.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

variable {R M d x y : ℝ} {w v f g : Scalar}

def Dominated (v w : Scalar) :=
  Continuous v ∧ ∀ t ∈ unitSeg, |v t| ≤ w t

theorem norm_dominated (hw : normalized w) :
    Dominated w w :=
  ⟨hw.1,fun t ht ↦ (abs_of_nonneg (hw.2.1 t ht)).le⟩

theorem Dominated.succ (hv : Dominated v w) :
    Dominated (fun t ↦ v t*t) w := by
  refine ⟨hv.1.mul continuous_id,?_⟩
  intro t ht
  rw [abs_mul,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) ht.2).trans (hv.2 _ ht)

theorem weighted_abs (hw : normalized w) (hv : Dominated v w)
    (hi : IntervalIntegrable (fun t ↦ v t*f t) volume (0:ℝ) 1)
    (hc : ∀ t ∈ unitSeg, |f t| ≤ M) :
    |∫ t in (0:ℝ)..1, v t*f t| ≤ M := by
  calc
    _ ≤ ∫ t in (0:ℝ)..1, ‖v t*f t‖ := by
      rw [← Real.norm_eq_abs]
      simp only [intervalIntegral.integral_of_le zero_le_one]
      exact norm_integral_le_integral_norm _
    _ ≤ ∫ t in (0:ℝ)..1, w t*M := by
      apply intervalIntegral.integral_mono_on zero_le_one hi.norm
        ((hw.1.mul continuous_const).intervalIntegrable _ _)
      intro t ht
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (hv.2 t ht) (hc t ht) (abs_nonneg _) (hw.2.1 t ht)
    _ = _ := by rw [intervalIntegral.integral_mul_const,hw.2.2,one_mul]

theorem avg_pair (hw : normalized w) (hv : Dominated v w)
    (hf : ContinuousOn f (zone R)) (hg : ContinuousOn g (zone R))
    (hx : x ∈ zone R) (hy : y ∈ zone R)
    (h : ∀ t ∈ unitSeg, Coupled M d (f (t*x)) (g (t*y))) :
    Coupled M d (avg v f x) (avg v g y) := by
  have hi : IntervalIntegrable (fun t ↦ v t*f (t*x)) volume (0:ℝ) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (avg_integrable hv.1 hf hx)
  have hj : IntervalIntegrable (fun t ↦ v t*g (t*y)) volume (0:ℝ) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (avg_integrable hv.1 hg hy)
  rw [avg_interval,avg_interval]
  refine ⟨weighted_abs hw hv (f := fun t ↦ f (t*x)) hi (fun t ht ↦ (h t ht).1),
    weighted_abs hw hv (f := fun t ↦ g (t*y)) hj (fun t ht ↦ (h t ht).2.1),?_⟩
  have ht : IntervalIntegrable (fun t ↦ v t * (f (t*x) - g (t*y))) volume (0:ℝ) 1 := by
    simpa only [mul_sub] using hi.sub hj
  have hh := weighted_abs hw hv (f := fun t ↦ f (t*x) - g (t*y)) ht
    (fun t ht ↦ (h t ht).2.2)
  simp only [mul_sub,intervalIntegral.integral_sub hi hj] at hh
  exact hh

#print axioms norm_dominated
#print axioms Dominated.succ
#print axioms weighted_abs
#print axioms avg_pair
end Helmholtz.Simple.FiniteMorse.RealArc
end
