import Helmholtz.P1S6WignerProfile
import Helmholtz.P1S6WignerAverage
import Helmholtz.P1S6WeakSymbols
import Helmholtz.P1S6CutBasic

/-! Lemma 6.3, lines 2513–2555. Class C. The fixed-time kernel support argument for symbols of order minus two, including the nonintegrable borderline in dimension two. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model Filter
open scoped Real
variable {t : ℝ} {χ : ContDiffBump (0:ℂ)} {K : Mask ℂ}

variable {a : Slice ℂ}

theorem masked_decay (hk : Realizes volume (density χ) K) (ht : 0 < t) (ha : Spatial a) :
    SymbolSequence orderMinusTwo (fun _ => K t a) := by
  have hh : K t a = avg volume (density χ) t a := mask_apply hk ha.1 decay_weight t 0
  rw [hh]
  exact avg_bounded (f:=fun _ => a) (t:=fun _ => t) (T:=t)
    ha.1 decay_weight (density_ok χ) (fun _ => ht) (fun _ => le_rfl)

theorem masked_pair (hk : Realizes volume (density χ) K) (ht : 0 < t)
    (ha : Spatial a) (f g : CompactTest) (z : ℂ) :
    (∫ ξ, (K t a (z,ξ):ℂ) * wigner f g z t ξ) =
    ∫ ξ, (a (z,ξ):ℂ) * (∫ y, (shield χ y:ℂ) * (plane t y ξ * window f g z y)) := by
  obtain ⟨C,hC⟩ := global_bound (f:=fun _ => a) ha.1 decay_weight.range
  have hφ : Continuous (density χ) := Complex.continuous_re.comp (Cutoff.kernel χ).continuous
  have hs : Continuous (fun ξ => a (z,ξ)) := (ha.1.1 0).continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨hw,hw'⟩ := wigner_summable f g z ht
  have he := transpose_average hφ (density_ok χ).integrable hs (fun ξ => hC 0 (z,ξ)) hw hw' t
  have hi : Integrable (window f g z) :=
    (window_smooth f g z).continuous.integrable_of_hasCompactSupport (window_compact f g z)
  simp only [wigner,shield_transform ht hi] at he
  rw [show K t a = avg volume (density χ) t a from mask_apply hk ha.1 decay_weight t 0]
  simpa only [wigner,avg,shift,Prod.mk_sub_mk,sub_zero,smul_eq_mul] using he

theorem masked_pair_zero (hk : Realizes volume (density χ) K) (ht : 0 < t)
    (hr : 2*π*χ.rOut ≤ 1/32) (ha : Spatial a) (f g : CompactTest)
    (hf : ∀ y, ‖y‖ ≤ 7/2 → f.val y = 0) (z : ℂ) :
    (∫ ξ, (K t a (z,ξ):ℂ) * wigner f g z t ξ) = 0 := by
  rw [masked_pair hk ht ha]
  refine integral_eq_zero_of_ae (ae_of_all _ fun ξ => ?_)
  dsimp only
  by_cases h : a (z,ξ) = 0
  · simp [h]
  have h₀ : ‖z‖ ≤ 3 := ha.2 _ h
  apply mul_eq_zero_of_right
  refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
  dsimp only
  by_cases hs : shield χ y = 0
  · simp [hs]
  have hy := shield_radius χ hr y hs
  have hn : ‖z - (2:ℝ)⁻¹ • y‖ ≤ 7/2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ)⁻¹)]
    linarith
  rw [window,hf _ hn,map_zero,zero_mul,mul_zero,mul_zero,Pi.zero_apply]

#print axioms masked_decay
#print axioms masked_pair
#print axioms masked_pair_zero
end Helmholtz.Instability.P1HS

