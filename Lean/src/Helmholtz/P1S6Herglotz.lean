import Helmholtz.P1Angular
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Section 6, lines 2281–2295, C. Rectangular Herglotz operators
from the incidence Hilbert space into a fixed compact disk. The Gram
formula follows by duality without selecting a pointwise representative
of the adjoint. -/
noncomputable section
open MeasureTheory ContinuousLinearMap Filter
open scoped InnerProduct
namespace Helmholtz.Instability.P1HS

variable {ι Ω X : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  (K : C(Ω,X))

def synthesize : X →L[ℂ] C(Ω,ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun g => ⟨fun x => inner ℂ (K x) g, K.continuous.inner continuous_const⟩
      map_add' := by intros; ext1; simp [inner_add_right]
      map_smul' := by intros; ext1; simp [inner_smul_right] }
    ‖K‖ (by
      intro g
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro x
      exact (norm_inner_le_norm (𝕜 := ℂ) (K x) g).trans
        (mul_le_mul_of_nonneg_right (K.norm_coe_le_norm x) (norm_nonneg _)))

def herglotz := (embed μ).comp (synthesize K)

omit [CompleteSpace X] in
theorem herglotz_ae (g : X) :
    (herglotz μ K g : Ω → ℂ) =ᵐ[μ] fun x => inner ℂ (K x) g :=
  embed_ae μ (synthesize K g)

variable (b : HilbertBasis ι ℂ X) [Countable ι]
include b in
omit [CompleteSpace X] in
theorem herglotz_energy :
    HasSum (fun i => ‖herglotz μ K (b i)‖^2) (∫ x, ‖K x‖^2 ∂μ) := by
  let G := fun i x => ‖synthesize K (b i) x‖^2
  have h (x : Ω) : HasSum (fun i => G i x) (‖K x‖^2) := by
    have he := energy (b.repr (K x))
    simp only [HilbertBasis.repr_apply_apply, LinearIsometryEquiv.norm_map] at he
    change HasSum (fun i => ‖inner ℂ (K x) (b i)‖^2) _
    simp_rw [norm_inner_symm (𝕜 := ℂ) (K x)]
    exact he
  have h₁ : Continuous (fun x => ‖K x‖^2) := K.continuous.norm.pow 2
  change HasSum (fun i => ‖embed μ (synthesize K (b i))‖^2) _
  simp_rw [embed_energy]
  refine hasSum_integral_of_dominated_convergence (F := G) G
    (fun i => ((synthesize K (b i)).continuous.norm.pow 2).aestronglyMeasurable)
    (fun i => ae_of_all μ fun x => le_of_eq (Real.norm_of_nonneg (sq_nonneg _)))
    (ae_of_all μ fun x => (h x).summable) ?_ (ae_of_all μ h)
  rw [show (fun x => ∑' i, G i x) = (fun x => ‖K x‖^2) from funext fun x => (h x).tsum_eq]
  exact h₁.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

theorem herglotz_lift :
    ∃ v : Columns ι (Waves μ), includeHS b v = herglotz μ K ∧
      ‖v‖ ^ 2 = ∫ x, ‖K x‖^2 ∂μ := lift b (herglotz_energy μ K b)

theorem gram_ae (f : Waves μ) :
    ((herglotz μ K ∘L (herglotz μ K)†) f : Ω → ℂ) =ᵐ[μ]
      fun x => ∫ y, inner ℂ (K x) (K y) * f y ∂μ := by
  filter_upwards [herglotz_ae μ K (((herglotz μ K)†) f)] with x hx
  rw [comp_apply,hx,adjoint_inner_right,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [herglotz_ae μ K (K x)] with y hy
  rw [hy]
  simp [RCLike.inner_apply,inner_conj_symm,mul_comm]

#print axioms herglotz_ae
#print axioms herglotz_energy
#print axioms herglotz_lift
#print axioms gram_ae
end Helmholtz.Instability.P1HS
