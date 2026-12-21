import CnTraceArc
import SmoothDerivatives

/-!
Appendix A, lines 2681–2688. Integrate on the whole continuum of interpolating segments. The auxiliary bound for Fubini is taken at a fixed smoothing scale only.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff ComplexConjugate
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Trace

def mix (x y : Plane) (θ : ℝ) := x + θ • (y-x)
def segment (X Y : ℝ → Plane) (θ t : ℝ) := mix (X t) (Y t) θ
def cost (F : Fn) (X Y : ℝ → Plane) (t : ℝ) :=
  ∫ θ in (0:ℝ)..1, F (segment X Y θ t)

theorem size_bounded {f : Fn} (hf : test f) :
    ∃ M : ℝ, 0 < M ∧ ∀ x, ‖size f x‖ ≤ M := by
  have h (i j : Fin 2) :=
    global_bound (test_route (test_route hf (basis j)) (basis i)).1.continuous
      (test_route (test_route hf (basis j)) (basis i)).2
  obtain ⟨a,ha,h₀₀⟩ := h 0 0
  obtain ⟨b,hb,h₁₀⟩ := h 1 0
  obtain ⟨c,hc,h₀₁⟩ := h 0 1
  obtain ⟨d,hd,h₁₁⟩ := h 1 1
  refine ⟨a+b+(c+d),by positivity,?_⟩
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (size_nn f x)]
  simpa only [size,row,Real.norm_eq_abs] using
    add_le_add (add_le_add (h₀₀ x) (h₁₀ x)) (add_le_add (h₀₁ x) (h₁₁ x))

variable {X Y U V : ℝ → Plane} {F : Fn} {a b c A r : ℝ} {O : Frame}

theorem segment_cont (hx : Continuous X) (hy : Continuous Y) (θ : ℝ) :
    Continuous (segment X Y θ) := hx.add ((hy.sub hx).const_smul θ)

theorem segment_deriv {t : ℝ} {u v : Plane} (hx : HasDerivAt X u t)
    (hy : HasDerivAt Y v t) (θ : ℝ) :
    HasDerivAt (segment X Y θ) (mix u v θ) t :=
  hx.add ((hy.sub hx).const_smul θ)

theorem mix_positive {u v : Plane} {θ : ℝ} (hx : c ≤ projection O u)
    (hy : c ≤ projection O v) (hθ : θ ∈ Icc 0 1) : c ≤ projection O (mix u v θ) := by
  rw [mix,map_add,map_smul,map_sub,smul_eq_mul]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hθ.2) (sub_nonneg.mpr hx),
    mul_nonneg hθ.1 (sub_nonneg.mpr hy)]

theorem cost_nn (X Y : ℝ → Plane) (hn : ∀ x, 0 ≤ F x) (t : ℝ) : 0 ≤ cost F X Y t :=
  intervalIntegral.integral_nonneg_of_forall zero_le_one (fun _ ↦ hn _)

theorem cost_cont (hF : Continuous F) (hx : Continuous X) (hy : Continuous Y)
    {M : ℝ} (hm : ∀ x, ‖F x‖ ≤ M) : Continuous (cost F X Y) := by
  let G := fun t θ ↦ F (segment X Y θ t)
  have hc (t : ℝ) : Continuous (G t) :=
    hF.comp (continuous_const.add (continuous_id.smul continuous_const))
  unfold cost
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  refine continuous_of_dominated (F := G) (fun t ↦ (hc t).aestronglyMeasurable)
    (fun t ↦ Eventually.of_forall (fun θ ↦ hm _)) (integrable_const M) ?_
  exact Eventually.of_forall (fun θ ↦ hF.comp (segment_cont hx hy θ))

theorem cost_swap (hF : Continuous F) (hx : Continuous X) (hy : Continuous Y)
    {M : ℝ} (hm : ∀ x, ‖F x‖ ≤ M) (hab : a ≤ b) :
    (∫ t in a..b, cost F X Y t) =
      ∫ θ in (0:ℝ)..1, ∫ t in a..b, F (segment X Y θ t) := by
  let G := fun t θ ↦ F (segment X Y θ t)
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  let ν : Measure ℝ := volume.restrict (Ioc 0 1)
  have hc : Continuous (Function.uncurry G) :=
    hF.comp ((hx.comp continuous_fst).add (continuous_snd.smul
      ((hy.comp continuous_fst).sub (hx.comp continuous_fst))))
  have hi : Integrable (Function.uncurry G) (μ.prod ν) :=
    (integrable_const M).mono' hc.aestronglyMeasurable (Eventually.of_forall fun z ↦ hm _)
  unfold cost
  simp_rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le zero_le_one]
  exact integral_integral_swap (f := G) hi

theorem cost_integral (hg : Supported F (A*r^2)) (hF : Continuous F)
    {M : ℝ} (hm : ∀ x, ‖F x‖ ≤ M) (hr : 0 < r) (hab : a ≤ b) (hc : 0 < c)
    (hx : Continuous X) (hy : Continuous Y) (hu : Continuous U) (hv : Continuous V)
    (hd : ∀ t ∈ Icc a b, HasDerivAt X (U t) t)
    (he : ∀ t ∈ Icc a b, HasDerivAt Y (V t) t)
    (hp : ∀ t ∈ Icc a b, c ≤ projection O (U t))
    (hq : ∀ t ∈ Icc a b, c ≤ projection O (V t)) :
    (∫ t in a..b, cost F X Y t) ≤ (b-a+A/c)*r := by
  rw [cost_swap hF hx hy hm hab,intervalIntegral.integral_of_le zero_le_one]
  let H := fun θ ↦ ∫ t in a..b, F (segment X Y θ t)
  have hH : Continuous H := by
    unfold H
    simp_rw [intervalIntegral.integral_of_le hab]
    exact continuous_of_dominated (F := fun θ t ↦ F (segment X Y θ t))
      (fun θ ↦ (hF.comp (segment_cont hx hy θ)).aestronglyMeasurable)
      (fun θ ↦ Eventually.of_forall fun t ↦ hm _) (integrable_const M)
      (Eventually.of_forall fun t ↦
        hF.comp (continuous_const.add (continuous_id.smul continuous_const)))
  have h₁ (θ : ℝ) (hθ : θ ∈ Icc 0 1) : H θ ≤ (b-a+A/c)*r :=
    hg.arc hF hr hab hc (segment_cont hx hy θ) (segment_cont hu hv θ)
      (fun t ht ↦ segment_deriv (hd t ht) (he t ht) θ)
      (fun t ht ↦ mix_positive (hp t ht) (hq t ht) hθ)
  rw [← intervalIntegral.integral_of_le zero_le_one]
  apply (intervalIntegral.integral_mono_on zero_le_one (hH.intervalIntegrable _ _)
    intervalIntegrable_const h₁).trans
  rw [intervalIntegral.integral_const,sub_zero,one_smul]

#print axioms size_bounded
#print axioms segment_cont
#print axioms segment_deriv
#print axioms mix_positive
#print axioms cost_nn
#print axioms cost_cont
#print axioms cost_swap
#print axioms cost_integral

end Helmholtz.Concentration.Shortening.Rounding.Trace
end
