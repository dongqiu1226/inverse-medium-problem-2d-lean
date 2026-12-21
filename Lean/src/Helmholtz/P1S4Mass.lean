import Helmholtz.P1S4Integral

/-! Lemma 4.7, lines 1162–1174, C. Both low-pass multipliers satisfy
a polynomial physical L¹ bound and a rapid Fourier L¹ bound. Constants
are written explicitly so the gain can be chosen after all losses. -/
noncomputable section
open MeasureTheory Helmholtz.Nontrapping Helmholtz.P1Tail Helmholtz.P1Pair
open Helmholtz.P1S4Integral Helmholtz.P1Low
open FourierTransform
open scoped SchwartzMap
namespace Helmholtz.P1S4Mass

structure Mass (q : Field) (S U G Q : ℝ) : Prop where
  space : Integrable q
  spectrum : Integrable (𝓕 q)
  physical : (∫ x, ‖q x‖) ≤ U*Q
  tail : (∫ ξ in exterior S, ‖𝓕 q ξ‖) ≤ G*Q

theorem physical (a β : 𝓢(Plane,ℂ)) {h ε : ℝ} (hh : 0 < h) (he : 0 < ε)
    (g : Signal) :
    (∫ x, ‖a x * 𝓕⁻ (low β h ε g) x‖) ≤
      ((∫ x, ‖a x‖)*budget β ε*h⁻¹)*‖g‖ := by
  let l := low β h ε g
  have hi : 0 ≤ ∫ x, ‖a x‖ := integral_nonneg fun _ => norm_nonneg _
  have hb := (low_bound β hh he g).2
  calc
    _ ≤ ∫ x, ‖a x‖ * (∫ ξ, ‖l ξ‖) := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (a.integrable.norm.mul_const _) ?_
      filter_upwards with x
      rw [norm_mul,Real.fourierInv_eq_fourier_neg]
      exact mul_le_mul_of_nonneg_left
        (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _) (norm_nonneg _)
    _ ≤ _ := by
      rw [integral_mul_const]
      exact (mul_le_mul_of_nonneg_left hb hi).trans_eq (by ring)

def constant (m : ℕ) (D L B δ : ℝ) :=
  let N := 40*(m+4)
  (2^N * P1Fourier.factor N * (D * L)) * B *
    δ^(3-40*((m:ℝ)+4)) * P1Short.massZ

theorem multiplier {ε δ h A : ℝ} (hd : 0 < δ) (hh : 0 < h) (he : 0 < ε)
    (m : ℕ) (ha : 0 ≤ A) {K : Set Plane} (hk : IsCompact K)
    (a β : 𝓢(Plane,ℂ)) (hK : tsupport (a : Plane → ℂ) ⊆ K)
    (hs : ∀ y, 2 < ‖y‖ → β y = 0) (v : Signal)
    (hder : ∀ j ≤ 40*(m+4), ∀ y ∈ K, ‖iteratedFDeriv ℝ j a y‖ ≤
      A*h^(-(39/40:ℝ)*(40*((m:ℝ)+4)))) :
    Mass (fun x => a x * 𝓕⁻ (low β h ε v) x) ((2*ε+δ)/h)
      ((∫ x, ‖a x‖)*budget β ε*h⁻¹)
      (constant m (volume.real K) A (budget β ε) δ * h^m) ‖v‖ := by
  have hi := (low_bound β hh he v).1
  refine ⟨product_integrable a.integrable hi,?_,physical a β hh he v,
    measured_tail hd hh he m ha hk a β hK hs v hder⟩
  rw [P1Fourier.physical_product a.integrable hi]
  exact conv_integrable hi (𝓕 a).integrable

theorem Mass.weaken {q : Field} {S U G Q U' G' : ℝ} (h : Mass q S U G Q)
    (hQ : 0 ≤ Q) (hu : U ≤ U') (hg : G ≤ G') : Mass q S U' G' Q :=
  ⟨h.space,h.spectrum,h.physical.trans (mul_le_mul_of_nonneg_right hu hQ),
    h.tail.trans (mul_le_mul_of_nonneg_right hg hQ)⟩

#print axioms physical
#print axioms multiplier
#print axioms Mass.weaken
end Helmholtz.P1S4Mass
end
