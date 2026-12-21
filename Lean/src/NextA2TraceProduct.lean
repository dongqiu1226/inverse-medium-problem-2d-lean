import NextA2Trace
import ScTranslation

/-! Appendix A. The compact convolution is taken against the original
weight with translation εz, hence its multiplier is sampled at εξ.
The area factor would be different for an unnormalized rescaled weight. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff ComplexConjugate
open Helmholtz.Concentration Helmholtz.Concentration.Virial
open Helmholtz.Nontrapping.EscapeGraph (posPhase)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (direct direct_translate)
namespace Helmholtz.Concentration.Shortening.Rounding.Trace

variable {f ρ : Fn}

theorem compact_smooth (hs : HasCompactSupport f) (hk : HasCompactSupport ρ) (ε : ℝ) :
    HasCompactSupport (smooth ρ f ε) := by
  have hc : Continuous (fun p : Plane × Plane => p.1 + ε • p.2) := by fun_prop
  apply HasCompactSupport.intro ((hs.isCompact.prod hk.isCompact).image hc)
  intro x hx
  rw [smooth]
  apply integral_eq_zero_of_ae
  filter_upwards with z
  rw [Pi.zero_apply]
  by_cases hz : z ∈ tsupport ρ
  · have he : x-ε • z ∉ tsupport f :=
      fun h => hx ⟨(x-ε • z,z),⟨h,hz⟩,sub_add_cancel _ _⟩
    rw [image_eq_zero_of_notMem_tsupport he,mul_zero]
  rw [image_eq_zero_of_notMem_tsupport hz,zero_mul]

theorem phase_dilation (ε : ℝ) (z ξ : Plane) :
    posPhase (-(ε • z)) ξ = conj (posPhase z (ε • ξ)) := by
  rw [posPhase,posPhase,← Complex.exp_conj,inner_neg_left,
    real_inner_smul_left,real_inner_smul_right]
  congr 1
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring

theorem direct_smooth (hc : Continuous f) (hs : HasCompactSupport f) (hρ : test ρ)
    (ε : ℝ) (ξ : Plane) :
    direct (lifted (smooth ρ f ε)) ξ = direct (lifted ρ) (ε • ξ) * direct (lifted f) ξ := by
  let K := fun x z : Plane => conj (posPhase x ξ) *
    ((ρ z : ℂ) * lifted f (x-ε • z))
  have hi : Integrable (Function.uncurry K) (volume.prod volume) := by
    have hk : Continuous (Function.uncurry K) := by
      have hr := hρ.1.continuous
      have h₁ : Continuous (fun p : Plane × Plane => conj (posPhase p.1 ξ)) := by
        unfold posPhase
        fun_prop
      have h₂ : Continuous (fun p : Plane × Plane => p.1-ε • p.2) := by fun_prop
      exact h₁.mul ((Complex.continuous_ofReal.comp (hr.comp continuous_snd)).mul
        (Complex.continuous_ofReal.comp (hc.comp h₂)))
    apply hk.integrable_of_hasCompactSupport
    have hm : Continuous (fun p : Plane × Plane => (p.1 + ε • p.2,p.2)) := by fun_prop
    apply HasCompactSupport.intro ((hs.isCompact.prod hρ.2.isCompact).image hm)
    rintro ⟨x,z⟩ hx
    by_cases hz : z ∈ tsupport ρ
    · have he : x-ε • z ∉ tsupport f :=
        fun h => hx ⟨(x-ε • z,z),⟨h,hz⟩,Prod.ext (sub_add_cancel _ _) rfl⟩
      simp [K,lifted,image_eq_zero_of_notMem_tsupport he]
    simp [K,image_eq_zero_of_notMem_tsupport hz]
  calc
    _ = ∫ x, ∫ z, K x z := by
      rw [direct]
      apply integral_congr_ae
      filter_upwards with x
      simp only [K,lifted,smooth,← integral_complex_ofReal,Complex.ofReal_mul,
        integral_const_mul]
    _ = ∫ z, ∫ x, K x z := integral_integral_swap hi
    _ = _ := by
      conv_rhs => rw [direct,← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with z
      calc
        _ = (ρ z : ℂ) * direct (fun x => lifted f (x+ -(ε • z))) ξ := by
          rw [direct,← integral_const_mul]
          apply integral_congr_ae
          filter_upwards with x
          simp only [K,sub_eq_add_neg]
          ring
        _ = _ := by rw [direct_translate,phase_dilation]; unfold lifted; ring

theorem convolution_rule : Convolution := by
  intro f ρ hc hs hρ ε hε
  have ht : test (smooth ρ f ε) :=
    ⟨Helmholtz.Paper.WKB.WFB1.blend_smooth hρ.1 hρ.2 hc hε,compact_smooth hs hρ.2 ε⟩
  refine ⟨ht,?_⟩
  intro O ξ η
  have hp : point O (ε*ξ) (ε*η) = ε • point O ξ η := by
    simp only [point,pair,map_add,map_smul,smul_add,smul_smul]
  rw [trace_total ht.1.continuous ht.2,trace_total hρ.1.continuous hρ.2,
    trace_total hc hs,hp,direct_smooth hc hs hρ]

end Helmholtz.Concentration.Shortening.Rounding.Trace
end
