import GeWKBPatch

/-!
Lemma 5.2, lines 1519–1527. Classification C.
Only the smoothed coefficient is assumed twice differentiable.
The derivative comparison uses the original coefficient at order one.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

variable {φ a b c : ScalarField} {x : Plane} {k : ℝ}

theorem pulse_norm (φ : ScalarField) (k : ℝ) (x : Plane) : ‖pulse φ k x‖ = 1 :=
  PhaseLift.wave_norm _

theorem axis_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Plane → E} (hu : DifferentiableAt ℝ u x) (i : Fin 2) :
    HasDerivAt (u ∘ lineAxis x i) (dirOne u x i) 0 := by
  have h : DifferentiableAt ℝ u (lineAxis x i 0) := by rwa [lineAxis_zero]
  have ht := h.hasFDerivAt.comp_hasDerivAt 0 (lineAxis_diff x i 0)
  rw [lineAxis_zero] at ht
  exact ht

theorem ansatz_difference (φ a b c : ScalarField) (k : ℝ) (x : Plane) :
    ansatz φ a c k x - ansatz φ a b k x =
      pulse φ k x * ((c x:ℂ)-(b x:ℂ))/(Complex.I*(k:ℂ)) := by
  rw [ansatz_val,ansatz_val,mix,mix]
  ring

theorem difference_axis (hφ : LocalC φ x) (ha : DifferentiableAt ℝ a x)
    (hc : DifferentiableAt ℝ c x) (hb : DifferentiableAt ℝ b x) (k : ℝ) (i : Fin 2) :
    dirOne (ansatz φ a c k) x i - dirOne (ansatz φ a b k) x i =
      (pulse φ k x * (freq k * ((dirOne φ x i : ℝ) : ℂ)) * ((c x:ℂ)-(b x:ℂ)) +
        pulse φ k x * (((dirOne c x i : ℝ) : ℂ)-((dirOne b x i : ℝ) : ℂ))) /
        (Complex.I*(k:ℂ)) := by
  have hd (f : ScalarField) (hf : DifferentiableAt ℝ f x) :
      DifferentiableAt ℝ (ansatz φ a f k) x := by
    have hp := hφ.diff
    unfold ansatz PhaseLift.Single.wkb PhaseLift.wave
    simp only [div_eq_mul_inv]
    have lift (g : Plane → ℝ) (hg : DifferentiableAt ℝ g x) :
        DifferentiableAt ℝ (fun w ↦ (g w : ℂ)) x :=
      Complex.ofRealCLM.differentiableAt.comp x hg
    exact (((lift _ ((differentiableAt_const _).mul hp |>.add
      (differentiableAt_const _))).mul (differentiableAt_const _)).cexp).mul
      ((lift a ha).add ((lift f hf).mul (differentiableAt_const _)))
  have h₁ := (axis_one (hd c hc) i).sub (axis_one (hd b hb) i)
  have h₂ := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
    (axis_one hc i)).sub (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (axis_one hb i))
  have h₃ := ((pulse_jet hφ k i).2.1.mul h₂).div_const (Complex.I*(k:ℂ))
  change HasDerivAt (fun t ↦ ansatz φ a c k (lineAxis x i t) -
    ansatz φ a b k (lineAxis x i t)) _ 0 at h₁
  simp only [ansatz_difference] at h₁
  simp only [Function.comp_def,Complex.ofRealCLM_apply,Pi.sub_apply,lineAxis_zero] at h₃
  exact h₁.unique h₃

theorem difference_size (φ a b c : ScalarField) (hk : 0 < k) (x : Plane) :
    ‖ansatz φ a c k x - ansatz φ a b k x‖ = |c x-b x|/k := by
  rw [ansatz_difference,norm_div,norm_mul,pulse_norm,one_mul,
    norm_mul,Complex.norm_I,one_mul,← Complex.ofReal_sub,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hk]

#print axioms pulse_norm
#print axioms axis_one
#print axioms ansatz_difference
#print axioms difference_axis
#print axioms difference_size
end Helmholtz.Paper.WKB
end
