import GeMotionPhase

/-!
Appendix B.2, lines 2951–2988. Classification C.
The factor one-half in the real momentum derivative is identified
with the complex coefficient table used by the transport proof.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

variable {J i : ℕ} {x p : Trajectory} {g : Multiplier} {μ : MetricJet}
  {t : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem NearC.cast {f : E → ℝ} {z : E} (hf : NearC J f z) :
    NearC J (fun y => (f y:ℂ)) z :=
  (NearC.of_contDiff Complex.ofRealCLM.contDiff (f z)).comp hf

theorem NearC.column {f : E → Plane} {z : E} (hf : NearC J f z) (l : Fin 2) :
    NearC J (fun y => f y l) z := by
  have h := (NearC.of_contDiff (J := J) (innerSL ℝ (basisVec l)).contDiff (f z)).comp hf
  apply h.congr
  filter_upwards with y
  change f y l = inner ℝ (basisVec l) (f y)
  rw [real_inner_comm, inner_basis]

theorem factor_regular (hg : localSmooth J g) (ht : t ∈ seg) :
    SmoothAt J (factorC g t) 0 :=
  ((hg.sample_at ht).cast.mono (show J ≤ J+1 by omega)).smooth_line

theorem momentum_regular (hp : localSmooth J p) (ht : t ∈ seg) (l : Fin 2) :
    SmoothAt J (momentumC p t l) 0 :=
  (((hp.sample_at ht).column l).cast.mono (show J ≤ J+1 by omega)).smooth_line

theorem coefficient_regular (hx : localSmooth J x) (hi : positionInside x)
    (hm : MetricSmooth J μ) (ht : t ∈ seg) (hj : i ≤ J) :
    SmoothAt J (sampleM μ (x t) i) 0 := by
  have h := (hm.local_at hj (hi t ht)).mono (show J+1 ≤ J+3 by omega)
  exact ((h.comp (hx.sample_at ht)).cast.mono (by omega : J ≤ J+1)).smooth_line

theorem force_regular (hx : localSmooth J x) (hi : positionInside x)
    (hm : MetricSmooth J μ) (ht : t ∈ seg) (l : Fin 2) (hj : i ≤ J) :
    SmoothAt J (sampleB μ (x t) l i) 0 := by
  have h := (hm.local_at hj (hi t ht)).axis_at (basisVec l) (by omega : J+1+1 ≤ J+3)
  have h₁ := ((h.comp (hx.sample_at ht)).cast.mono (by omega : J ≤ J+1))
  apply NearC.smooth_line
  filter_upwards [h₁] with u hu
  unfold sampleB half
  simp only [div_eq_mul_inv]
  exact hu.mul contDiffAt_const

theorem metric_cast (μ : MetricJet) (x : Positions) (J : ℕ) (u : ℝ) :
    polynomialReal J (sampleM μ x) u = (metricValue μ J (x u) u:ℂ) := by
  simp [polynomialReal,sampleM,metricValue]

theorem force_cast (μ : MetricJet) (x : Positions) (J : ℕ) (l : Fin 2) (u : ℝ) :
    polynomialReal J (sampleB μ x l) u = (force μ J (x u) l u:ℂ) := by
  simp [polynomialReal,sampleB,half,force]

theorem kinetic_cast (p : Trajectory) (t u : ℝ) :
    kinetic (momentumC p t) u = (‖p t u‖^2 : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp [kinetic,momentumC,sq]

theorem force_trace (hx : localSmooth J x) (hi : positionInside x)
    (hp : localSmooth J p) (hl : localLaws J μ x p g) (l : Fin 2) :
    SingleTrace J (fun t => momentumC p t l)
      (fun t u => factorC g t u * polynomialReal J (sampleB μ (x t) l) u) := by
  have h₁ : ∀ t ∈ seg,
      NearC (J+1) (ambient (liftFlow (fun t => momentumC p t l))) (t,0,0) :=
    fun _ ht => ((hp.lift ht 0).column l).cast
  apply single_trace h₁
  intro t ht
  apply time_axis_eq (h₁ t (inside ht))
  filter_upwards [hl.nearby hx hi ht 0] with y hy
  change HasDerivAt (fun s => (p s y.2.1 l:ℂ))
    ((g y.1 y.2.1:ℂ) * polynomialReal J (sampleB μ (x y.1) l) y.2.1) y.1
  rw [force_cast, ← Complex.ofReal_mul]
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y.1 (hy.2.1 l)

#print axioms NearC.cast
#print axioms NearC.column
#print axioms factor_regular
#print axioms momentum_regular
#print axioms coefficient_regular
#print axioms force_regular
#print axioms metric_cast
#print axioms force_cast
#print axioms kinetic_cast
#print axioms force_trace
end Helmholtz.Concentration.BTwo.Ge
end
