import Helmholtz.P1S6Herglotz
import Mathlib.MeasureTheory.Integral.Prod

/-! Section 6, lines 2489–2503, C. Adjoint calculation on a compact
disk. Only integrability of the kernel on the square is required, so
logarithmic singularities on the diagonal are allowed. -/
noncomputable section
open MeasureTheory ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {K : Ω → Ω → ℂ} {R : Waves μ →L[ℂ] Waves μ}

def Represents (μ : Measure Ω) [IsFiniteMeasure μ] (R : Waves μ →L[ℂ] Waves μ)
    (K : Ω → Ω → ℂ) : Prop :=
  ∀ f : C(Ω,ℂ), (R (embed μ f) : Ω → ℂ) =ᵐ[μ] fun x => ∫ y, K x y * f y ∂μ

omit [IsFiniteMeasure μ] in
theorem bounded_tests
    (hk : Integrable (Function.uncurry K) (μ.prod μ)) (f g : C(Ω,ℂ)) :
    Integrable (Function.uncurry (fun x y => conj (f x)*(K x y * g y))) (μ.prod μ) := by
  have h₁ : AEStronglyMeasurable (fun p : Ω × Ω => g p.2) (μ.prod μ) :=
    g.continuous.aestronglyMeasurable.comp_snd
  have h₂ : AEStronglyMeasurable (fun p : Ω × Ω => conj (f p.1)) (μ.prod μ) :=
    f.continuous.star.aestronglyMeasurable.comp_fst
  exact (hk.mul_bdd h₁ (ae_of_all _ fun p => g.norm_coe_le_norm p.2)).bdd_mul h₂
    (ae_of_all _ fun p => by rw [Complex.norm_conj]; exact f.norm_coe_le_norm p.1)

theorem kernel_form (h : Represents μ R K) (f g : C(Ω,ℂ)) :
    inner ℂ (embed μ f) (R (embed μ g)) =
      ∫ x, ∫ y, conj (f x) * (K x y * g y) ∂μ ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [embed_ae μ f,h g] with x hx hy
  rw [hx,hy,RCLike.inner_apply,integral_const_mul]
  exact mul_comm _ _

theorem kernel_transpose (hk : Integrable (Function.uncurry K) (μ.prod μ))
    (h : Represents μ R K) (f g : C(Ω,ℂ)) :
    inner ℂ (R (embed μ f)) (embed μ g) =
      ∫ x, ∫ y, conj (f x) * (conj (K y x) * g y) ∂μ ∂μ := by
  rw [← inner_conj_symm, kernel_form h g f,integral_integral_swap (bounded_tests hk g f),
    ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [map_mul,starRingEnd_self_apply]
  ring

theorem kernel_selfadjoint (hd : DenseRange (embed μ))
    (hk : Integrable (Function.uncurry K) (μ.prod μ))
    (hs : ∀ x y, conj (K y x) = K x y) (h : Represents μ R K) : R† = R := by
  apply ContinuousLinearMap.ext
  refine congrFun (hd.equalizer (R†).continuous R.continuous ?_)
  funext g
  apply ext_inner_left ℂ
  refine congrFun (hd.equalizer (g := fun x => inner ℂ x ((R†) (embed μ g)))
    (h := fun x => inner ℂ x (R (embed μ g))) (by fun_prop) (by fun_prop) ?_)
  funext f
  simp only [Function.comp_apply]
  rw [adjoint_inner_right,kernel_transpose hk h,kernel_form h]
  simp_rw [hs]

#print axioms bounded_tests
#print axioms kernel_form
#print axioms kernel_transpose
#print axioms kernel_selfadjoint
end Helmholtz.Instability.P1HS
