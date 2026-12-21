import Helmholtz.P1S5HalfPlane
import Helmholtz.P1S5Decay

/-!
Class C. Lemma 5.9, source/main.tex 3131–3142.
The rational multiplier obtained from a shift by two angular frequencies
has a one-sided real Laplace representation. Fubini preserves the
forbidden half-line under multiplication by this factor.
-/
noncomputable section
namespace Helmholtz.P1S5Slice
open MeasureTheory Real Set Filter
set_option maxHeartbeats 1350000

variable {s h ν : ℝ} {f : ℝ → ℂ}

theorem factor_laplace (s h x : ℝ) :
    (∫ u : ℝ in Ioi 0, (exp (-u):ℂ)*osc (s*h*u) x) = factor s h x := by
  let a := -(1-Complex.I*(s:ℂ)*h*x)
  have ha : a.re < 0 := by simp [a]
  have he (u : ℝ) : (exp (-u):ℂ)*osc (s*h*u) x = Complex.exp (a*u) := by
    unfold osc a
    rw [Complex.ofReal_exp,← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [he]
  rw [integral_exp_mul_complex_Ioi ha 0]
  simp [a,factor]
  rw [show Complex.I*(s:ℂ)*h*x-1 = -(1-Complex.I*(s:ℂ)*h*x) by ring]
  rw [neg_div_neg_eq,one_div]

theorem laplace_commute (hf : Integrable f) (s h ν : ℝ) :
    (∫ x : ℝ, osc (s*ν) x*(factor s h x*f x)) =
      ∫ u : ℝ in Ioi 0, (exp (-u):ℂ)*(∫ x : ℝ, osc (s*(ν+h*u)) x*f x) := by
  let K := fun x u : ℝ => (exp (-u):ℂ)*(osc (s*(ν+h*u)) x*f x)
  have hi : Integrable (Function.uncurry K)
      ((volume : Measure ℝ).prod (volume.restrict (Ioi 0))) := by
    have hc : Continuous (fun p : ℝ × ℝ => osc (s*(ν+h*p.2)) p.1) := by
      unfold osc
      fun_prop
    have he : Continuous (fun p : ℝ × ℝ => (exp (-p.2):ℂ)) := by fun_prop
    have hi := hf.norm.mul_prod (integrableOn_exp_neg_Ioi 0)
    refine hi.mono' (he.aestronglyMeasurable.mul
      (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_fst)) ?_
    filter_upwards with p
    simp only [Function.uncurry,K,norm_mul,norm_osc,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (exp_pos _),mul_one,mul_comm,le_refl]
  have he (x : ℝ) : osc (s*ν) x*(factor s h x*f x) = ∫ u : ℝ in Ioi 0, K x u := by
    rw [← factor_laplace,← integral_mul_const,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with u
    have hs : osc (s*(ν+h*u)) x = osc (s*ν) x*osc (s*h*u) x := by
      unfold osc
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    unfold K
    rw [hs]
    ring
  simp_rw [he]
  rw [integral_integral_swap hi]
  simp_rw [K,integral_const_mul]

theorem Orth.factor (hf : Orth s f) (hi : Integrable f) (hh : 0 < h) :
    Orth s (fun x => factor s h x*f x) := by
  intro ν hn
  rw [laplace_commute hi]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hp : 0 < u := hu
  rw [hf (ν+h*u) (by positivity),mul_zero]
  rfl

#print axioms factor_laplace
#print axioms laplace_commute
#print axioms Orth.factor
end Helmholtz.P1S5Slice
end
