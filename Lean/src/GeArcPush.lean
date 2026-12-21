import GeArcExterior

/-!
Lemma 5.6, lines 1776–1793. Classification A/C.
A direct substitution via the primitive, with the phase and Jacobian
in the same interval integral.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

variable {b κ L k σ : ℝ} {T τ ψ : Scalar} {A B : ZAmp}

theorem change_real (hb : 0 < b) (hT : First T τ (-b) b)
    {f : ZAmp} (hf : Continuous f) :
    (∫ t in T (-b)..T b, f t) = ∫ x in (-b)..b, (τ x:ℂ)*f (T x) := by
  let F := fun u ↦ ∫ t in T (-b)..u, f t
  have hh : -b ≤ b := by linarith
  have hd (x : ℝ) (hx : x ∈ sym b) :
      HasDerivAt (fun t ↦ F (T t)) ((τ x:ℂ)*f (T x)) x := by
    have hd₁ : HasDerivAt F (f (T x)) (T x) :=
      intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
        hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
    have hr := hd₁.hasFDerivAt.comp_hasDerivAt x (hT.1 x hx)
    refine hr.congr_deriv ?_
    change τ x • f (T x) = (τ x:ℂ)*f (T x)
    exact Complex.real_smul
  have hi : IntervalIntegrable (fun x ↦ (τ x:ℂ)*f (T x)) volume (-b) b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hh]
    exact (Complex.continuous_ofReal.comp_continuousOn hT.2).mul (hf.comp_continuousOn hT.cont)
  have ht : (∫ x in (-b)..b, (τ x:ℂ)*f (T x)) = F (T b) - F (T (-b)) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hi
    intro x hx
    rw [uIcc_of_le hh] at hx
    exact hd x hx
  simpa [F] using ht.symm

theorem modulation_push (L σ : ℝ) (ψ : Scalar) (t t₀ x : ℝ)
    (he : ψ t = ψ t₀ + σ*x^2/2) :
    modulation L ψ t = modulation L ψ t₀ * quad (σ*L) x := by
  rw [modulation,modulation,quad,← Complex.exp_add,he]
  congr 1
  unfold rate
  push_cast
  ring

theorem incident_push (hb : 0 < b) (hT : First T τ (-b) b)
    (L k σ : ℝ) (hψ : Continuous ψ) (hA : Continuous A) (hB : Continuous B)
    (he : ∀ x ∈ sym b, ψ (T x) = ψ (T 0) + σ*x^2/2)
    {p : Amp b} {f g : ZAmp} (hf : FirstC f g b)
    (hp : ∀ x ∈ sym b, (p.f x:ℂ) = (τ x:ℂ)*A (T x))
    (hg : ∀ x ∈ sym b, f x = (τ x:ℂ)*B (T x)) :
    incident L k (T (-b)) (T b) ψ A B =
      measured (σ*L) k p f (modulation L ψ (T 0)) 0 := by
  have hh : -b ≤ b := by linarith
  have hi := arc_mem hh (σ*L) p.reg.1.cont
  have hc : ContinuousOn f (Icc (-b) b) :=
    fun x hx ↦ (hf.1 x hx).continuousAt.continuousWithinAt
  have hj : IntervalIntegrable (fun x ↦ quad (σ*L) x * f x) volume (-b) b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hh]
    exact (quad_cont _).continuousOn.mul hc
  have hv : Continuous (fun t ↦ modulation L ψ t * (A t + B t/(k:ℂ))) := by
    exact (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp hψ))).mul
      (hA.add (hB.div_const (k:ℂ)))
  unfold incident modulated measured Amp.wave osc complexWave
  rw [change_real hb hT hv,add_zero,div_eq_mul_inv (∫ x in (-b)..b, quad (σ*L) x * f x),
    ← intervalIntegral.integral_mul_const,← intervalIntegral.integral_add hi
      (hj.mul_const _),← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hh] at hx
  dsimp only
  rw [modulation_push L σ ψ _ _ x (he x hx),hp x hx,hg x hx,div_eq_mul_inv]
  ring

#print axioms change_real
#print axioms modulation_push
#print axioms incident_push
end Helmholtz.Simple.FiniteMorse.RealArc
end
