import Mathlib.MeasureTheory.Function.Holder
import Helmholtz.P1Angular

/-! Lemma 6.3, lines 2513–2555. Class C. Construction of multiplication operators on the measurement region by the L∞-L² Hölder pairing. -/
noncomputable section
open MeasureTheory ContinuousLinearMap Filter Set
open scoped InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {A F : Waves μ →L[ℂ] Waves μ} {T : Kernel Ω} {B : Ω → Ω → ℂ}

variable (μ) (q : C(Ω,ℂ))

def pointwise : Waves μ →L[ℂ] Waves μ :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL μ ⊤ 2 2 (ContinuousMap.toLp ⊤ μ ℂ q)

theorem pointwise_ae (v : Waves μ) : (pointwise μ q v : Ω → ℂ) =ᵐ[μ] fun y => q y * v y := by
  refine EventuallyEq.trans ((ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2)
    (ContinuousMap.toLp ⊤ μ ℂ q) v) ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := ⊤) (𝕜 := ℂ) μ q] with y hy
  rw [hy]
  rfl

theorem pointwise_embed (f : C(Ω,ℂ)) : pointwise μ q (embed μ f) = embed μ (q*f) := by
  apply Lp.ext
  filter_upwards [pointwise_ae μ q (embed μ f),embed_ae μ f,embed_ae μ (q*f)] with y hy hz hw
  rw [hy,hz,hw]
  rfl

theorem pointwise_bound {c : ℝ} (hc : 0 ≤ c) (h : ∀ y, ‖q y‖ ≤ c) :
    ‖pointwise μ q‖ ≤ c := by
  apply opNorm_le_bound _ hc
  intro v
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [pointwise_ae μ q v] with y hy
  rw [hy,norm_mul]
  exact mul_le_mul_of_nonneg_right (h y) (norm_nonneg _)

theorem pointwise_symm (h : ∀ y, conj (q y) = q y) : (pointwise μ q)† = pointwise μ q := by
  ext1 f
  apply ext_inner_left ℂ
  intro g
  rw [adjoint_inner_right,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [pointwise_ae μ q g,pointwise_ae μ q f] with y hy hz
  rw [hy,hz,RCLike.inner_apply,RCLike.inner_apply,map_mul,h]
  ring

theorem pointwise_fix {κ : C(Ω,ℂ)} (h : ∀ y, κ y * q y = q y) (f : Waves μ) :
    pointwise μ κ (pointwise μ q f) = pointwise μ q f := by
  apply Lp.ext
  filter_upwards [pointwise_ae μ κ (pointwise μ q f),pointwise_ae μ q f] with y hy hz
  rw [hy,hz,← mul_assoc,h]

#print axioms pointwise_ae
#print axioms pointwise_embed
#print axioms pointwise_bound
#print axioms pointwise_symm
#print axioms pointwise_fix
end Helmholtz.Instability.P1HS

