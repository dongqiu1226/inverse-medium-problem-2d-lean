import Helmholtz.P1HS
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Section 6, lines 2298–2304, 2483–2484, C.
The HS norm of an angular integral operator and the derivatives of its kernel.
No point evaluations on L² equivalence classes are used as linear functionals. -/

noncomputable section
open ContinuousLinearMap MeasureTheory Filter
open scoped InnerProduct ComplexConjugate Topology
namespace Helmholtz.Instability.P1HS

variable {ι Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

abbrev Kernel (Ω : Type*) [TopologicalSpace Ω] := C(Ω, C(Ω, ℂ))
abbrev Waves {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) := Lp ℂ 2 μ

def embed : C(Ω, ℂ) →L[ℂ] Waves μ := ContinuousMap.toLp 2 μ ℂ

theorem embed_ae (f : C(Ω, ℂ)) : (embed μ f : Ω → ℂ) =ᵐ[μ] f :=
  ContinuousMap.coeFn_toLp μ f

theorem embed_energy (f : C(Ω, ℂ)) :
    ‖embed μ f‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  have h := L2.inner_def (𝕜 := ℂ) (embed μ f) (embed μ f)
  simp_rw [inner_self_eq_norm_sq_to_K] at h
  change (‖embed μ f‖ : ℂ)^2 = ∫ x, (‖(embed μ f) x‖ : ℂ)^2 ∂μ at h
  simp_rw [← Complex.ofReal_pow] at h
  rw [integral_complex_ofReal] at h
  refine (Complex.ofReal_injective h).trans (integral_congr_ae ?_)
  filter_upwards [embed_ae μ f] with x hx
  rw [hx]

def row (F : Kernel Ω) : C(Ω, Waves μ) :=
  ⟨fun x => embed μ (star (F x)), (embed μ).continuous.comp F.continuous.star⟩

def response (F : Kernel Ω) (g : Waves μ) : C(Ω, ℂ) :=
  ⟨fun x => inner ℂ (row μ F x) g, (row μ F).continuous.inner continuous_const⟩

/-- Actual bilinear integral, with complex conjugation used only to
construct the Riesz representative. -/
theorem response_eq (F : Kernel Ω) (g : Waves μ) (x : Ω) :
    response μ F g x = ∫ y, F x y * g y ∂μ := by
  change inner ℂ (embed μ (star (F x))) g = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [embed_ae μ (star (F x))] with y hy
  rw [hy]
  simp [RCLike.inner_apply, mul_comm]

variable (b : HilbertBasis ι ℂ (Waves μ))

theorem row_parseval (F : Kernel Ω) (x : Ω) :
    HasSum (fun i => ‖response μ F (b i) x‖^2) (‖row μ F x‖^2) := by
  have h := energy (b.repr (row μ F x))
  simp only [HilbertBasis.repr_apply_apply, LinearIsometryEquiv.norm_map] at h
  change HasSum (fun i => ‖inner ℂ (row μ F x) (b i)‖^2) _
  simp_rw [norm_inner_symm (𝕜 := ℂ) (row μ F x)]
  exact h

variable [Countable ι]

theorem row_sum (F : Kernel Ω) :
    HasSum (fun i => ‖embed μ (response μ F (b i))‖^2)
      (∫ x, ‖row μ F x‖^2 ∂μ) := by
  simp_rw [embed_energy]
  let G := fun i x => ‖response μ F (b i) x‖^2
  have hcont : Continuous (fun x => ‖row μ F x‖^2) := (row μ F).continuous.norm.pow 2
  refine hasSum_integral_of_dominated_convergence (F := G) G
    (fun i => ((response μ F (b i)).continuous.norm.pow 2).aestronglyMeasurable)
    (fun i => ae_of_all μ fun x => le_of_eq (Real.norm_of_nonneg (sq_nonneg _)))
    (ae_of_all μ fun x => (row_parseval μ b F x).summable) ?_
    (ae_of_all μ fun x => row_parseval μ b F x)
  have e : (fun x => ∑' i, G i x) = (fun x => ‖row μ F x‖^2) :=
    funext fun x => (row_parseval μ b F x).tsum_eq
  rw [e]
  exact hcont.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

def columns (F : Kernel Ω) : Columns ι (Waves μ) :=
  ⟨fun i => embed μ (response μ F (b i)), memℓp_gen (by simpa using (row_sum μ b F).summable)⟩

theorem kernel_energy (F : Kernel Ω) :
    ‖columns μ b F‖^2 = ∫ x, ∫ y, ‖F x y‖^2 ∂μ ∂μ := by
  refine ((energy (columns μ b F)).unique (row_sum μ b F)).trans (integral_congr_ae ?_)
  filter_upwards with x
  change ‖embed μ (star (F x))‖ ^ 2 = _
  rw [embed_energy]
  simp

theorem kernel_bound (F : Kernel Ω) :
    ‖columns μ b F‖ ≤ μ.real Set.univ * ‖F‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [(energy (columns μ b F)).unique (row_sum μ b F)]
  have hcont : Continuous (fun x => ‖row μ F x‖^2) := (row μ F).continuous.norm.pow 2
  have h (x : Ω) : ‖row μ F x‖^2 ≤ μ.real Set.univ * ‖F‖^2 := by
    change ‖embed μ (star (F x))‖ ^ 2 ≤ _
    rw [embed_energy, ← smul_eq_mul, ← integral_const]
    refine integral_mono (((star (F x)).continuous.norm.pow 2).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact)
        (integrable_const _) ?_
    intro y
    simp only [ContinuousMap.star_apply, norm_star]
    exact pow_le_pow_left₀ (norm_nonneg _) (((F x).norm_coe_le_norm y).trans
      (F.norm_coe_le_norm x)) 2
  refine (integral_mono (hcont.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact) (integrable_const _) h).trans_eq ?_
  rw [integral_const, smul_eq_mul]
  ring

def kernelMap : Kernel Ω →L[ℝ] Columns ι (Waves μ) :=
  LinearMap.mkContinuous
    { toFun := columns μ b
      map_add' := by
        intro F G
        apply lp.ext
        funext i
        change embed μ (response μ (F + G) (b i)) =
          embed μ (response μ F (b i)) + embed μ (response μ G (b i))
        rw [← map_add]
        congr 1
        ext1 x
        simp [response, row, inner_add_left]
      map_smul' := by
        intro r F
        apply lp.ext
        funext i
        change embed μ (response μ (r • F) (b i)) = r • embed μ (response μ F (b i))
        rw [← map_smul_of_tower]
        congr 1
        ext1 x
        simp [response, row, map_smul_of_tower, ← Complex.coe_smul, inner_smul_left] }
    (μ.real Set.univ) (kernel_bound μ b)

#print axioms embed_ae
#print axioms embed_energy
#print axioms response_eq
#print axioms row_parseval
#print axioms row_sum
#print axioms kernel_energy
#print axioms kernel_bound
end Helmholtz.Instability.P1HS

