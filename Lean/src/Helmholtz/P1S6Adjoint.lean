import Helmholtz.P1S6Herglotz
import Mathlib.MeasureTheory.Integral.Prod

/-! Section 6, lines 2284–2295 and 2489–2503, C. Adjoint of the
rectangular kernel between two distinct compact L² spaces. -/
noncomputable section
open MeasureTheory ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS
variable {Ω Γ : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] [TopologicalSpace Γ] [CompactSpace Γ] [MeasurableSpace Γ] [BorelSpace Γ]
  (μ : Measure Ω) [IsFiniteMeasure μ] (ν : Measure Γ) [IsFiniteMeasure ν]
  (K : C(Ω,C(Γ,ℂ)))

def rectRows : C(Ω,Waves ν) :=
  ⟨fun x => embed ν (star (K x)),(embed ν).continuous.comp K.continuous.star⟩

def rect := herglotz μ (rectRows ν K)

theorem rect_ae (g : Waves ν) :
    (rect μ ν K g : Ω → ℂ) =ᵐ[μ] fun x => ∫ t, K x t*g t ∂ν := by
  filter_upwards [herglotz_ae μ (rectRows ν K) g] with x hx
  rw [rect,hx,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [embed_ae ν (star (K x))] with t ht
  change inner ℂ (embed ν (star (K x)) t) (g t) = _
  rw [ht]
  simp [RCLike.inner_apply,mul_comm]

def transposeKernel : C(Γ,C(Ω,ℂ)) :=
  ContinuousMap.curry (⟨fun p => conj (K p.2 p.1),by fun_prop⟩ : C(Γ × Ω,ℂ))

theorem rect_form (f : Waves μ) (g : Waves ν) :
    inner ℂ f (rect μ ν K g) = ∫ x, ∫ t, conj (f x)*(K x t * g t) ∂ν ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [rect_ae μ ν K g] with x hx
  rw [hx,RCLike.inner_apply,integral_const_mul]
  exact mul_comm _ _

variable [SecondCountableTopology Γ]

theorem rect_integrable (f : Waves μ) (g : Waves ν) :
    Integrable (Function.uncurry (fun x t => conj (f x)*(K x t * g t))) (μ.prod ν) := by
  have hf : Integrable (fun x => conj (f x)) μ := by
    refine ((Lp.memLp f).integrable (by norm_num)).norm.mono'
      (Lp.aestronglyMeasurable f).star (ae_of_all _ fun x => ?_)
    exact (Complex.norm_conj _).le
  have hg := (Lp.memLp g).integrable (by norm_num)
  have hc : Continuous (fun p : Ω × Γ => K p.1 p.2) := by fun_prop
  have hh := (hf.mul_prod hg).mul_bdd hc.aestronglyMeasurable
    (ae_of_all (μ.prod ν) (fun p =>
      ((K p.1).norm_coe_le_norm p.2).trans (K.norm_coe_le_norm p.1)))
  refine hh.congr (ae_of_all _ fun p => ?_)
  simp only [Function.uncurry]
  ring

theorem rect_adjoint : (rect μ ν K)† = rect ν μ (transposeKernel K) := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℂ
  intro g
  rw [adjoint_inner_right,← inner_conj_symm,rect_form,rect_form,
    integral_integral_swap (rect_integrable μ ν K f g),← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change conj (conj (f x)*(K x t * g t)) = conj (g t)*(conj (K x t) * f x)
  simp only [map_mul,starRingEnd_self_apply]
  ring

#print axioms rect_ae
#print axioms rect_form
#print axioms rect_integrable
#print axioms rect_adjoint
end Helmholtz.Instability.P1HS
