import Helmholtz.P1S6Symmetric
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Section 6, lines 2281–2295, 2490–2508, C. Free resolvent jump
from the symmetric real part and the plane-wave Gram kernel. -/
noncomputable section
open MeasureTheory ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

variable {Ω X : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  {K : Ω → Ω → ℂ} {G : Waves μ →L[ℂ] Waves μ} (U : C(Ω,X)) (z : ℂ)

theorem gram_split (hk : Integrable (Function.uncurry K) (μ.prod μ))
    (hG : Represents μ G (fun x y => K x y + z * inner ℂ (U x) (U y))) :
    Represents μ (G - z • (herglotz μ U ∘L (herglotz μ U)†)) K := by
  intro f
  let T := herglotz μ U ∘L (herglotz μ U)†
  change (G (embed μ f) - z • T (embed μ f) : Waves μ) =ᵐ[μ] _
  filter_upwards [hG f,gram_ae μ U (embed μ f),
    Lp.coeFn_sub (G (embed μ f)) (z • T (embed μ f)), Lp.coeFn_smul z (T (embed μ f)),
    hk.prod_right_ae] with x hx ht he hs hi
  rw [he,Pi.sub_apply,hx,hs,Pi.smul_apply,smul_eq_mul]
  have hg : T (embed μ f) x = ∫ y, inner ℂ (U x) (U y) * f y ∂μ := by
    refine ht.trans (integral_congr_ae ?_)
    filter_upwards [embed_ae μ f] with y hy
    rw [hy]
  rw [hg,← integral_const_mul]
  have h₁ : Integrable (fun y => K x y * f y) μ :=
    hi.mul_bdd f.continuous.aestronglyMeasurable (ae_of_all _ f.norm_coe_le_norm)
  have h₂ : Integrable (fun y => z * (inner ℂ (U x) (U y) * f y)) μ :=
    (show Continuous (fun y => z * (inner ℂ (U x) (U y) * f y)) by fun_prop
      ).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  rw [sub_eq_iff_eq_add,← integral_add h₁ h₂]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by dsimp; ring

theorem gram_jump (hd : DenseRange (embed μ)) (hz : conj z = -z)
    (hk : Integrable (Function.uncurry K) (μ.prod μ))
    (hs : ∀ x y, conj (K y x) = K x y)
    (hG : Represents μ G (fun x y => K x y + z * inner ℂ (U x) (U y))) :
    G - G† = (2*z) • (herglotz μ U ∘L (herglotz μ U)†) := by
  have h := kernel_selfadjoint hd hk hs (gram_split U z hk hG)
  rw [map_sub,map_smulₛₗ,adjoint_comp,adjoint_adjoint,hz,neg_smul,sub_neg_eq_add] at h
  rw [two_mul,add_smul]
  exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp h.symm).trans (by abel))

#print axioms gram_split
#print axioms gram_jump
end Helmholtz.Instability.P1HS
