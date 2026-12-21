import Helmholtz.P1S4Profiles
import Helmholtz.P1S4CFCFourier

/-! Lemma 4.4, C. Two fixed Schwartz functions of the
resolvent, one giving the bounded real clock and one supplying
the final resolvent factor. They do not depend on s, h or m. -/
noncomputable section
open Set Filter Topology Metric Helmholtz.P1S4Calculus
open Helmholtz.Interfaces Helmholtz.P1S4Evolution
open scoped ContDiff SchwartzMap
namespace Helmholtz.P1S4Profile

structure Clock (χ : ℝ → ℝ) (q g : 𝓢(ℝ,ℂ)) : Prop where
  data : Profile χ
  real : ∀ r, star (q r) = q r
  active : ∀ r : ℝ, r⁻¹-1 ∈ tsupport χ → q r = ((r⁻¹-1:ℝ):ℂ)
  scaled : ∀ r : ℝ, g r = ((1+(r⁻¹-1):ℝ):ℂ) * (χ (r⁻¹-1):ℂ)

variable {χ : ℝ → ℝ} {q g : 𝓢(ℝ,ℂ)}

theorem Profile.clock (H : Profile χ) : ∃ q g : 𝓢(ℝ,ℂ), Clock χ q g := by
  obtain ⟨η,hη,h₁⟩ := H.enlarge
  have hQ : Profile (fun t => t * η t) :=
    ⟨contDiff_id.mul hη.smooth,hη.compact.mul_left,
      (tsupport_mul_subset_right (f:=id) (g:=η)).trans hη.positive⟩
  have hG : Profile (fun t => (1+t)*χ t) :=
    ⟨(contDiff_const.add contDiff_id).mul H.smooth,H.compact.mul_left,
      (tsupport_mul_subset_right (f:=fun t : ℝ => 1+t) (g:=χ)).trans H.positive⟩
  obtain ⟨q,hq⟩ := hQ.schwartz
  obtain ⟨g,hg⟩ := hG.schwartz
  refine ⟨q,g,H,fun r => ?_,fun r hr => ?_,fun r => ?_⟩
  · simp [hq]
  · rw [hq,h₁ _ hr,mul_one]
  · rw [hg,Complex.ofReal_mul]

theorem Clock.self {A : Op} (H : Clock χ q g) (_ha : IsSelfAdjoint A) :
    IsSelfAdjoint (smooth A q) := by
  rw [isSelfAdjoint_iff,smooth,← cfc_star]
  exact cfc_congr fun z _ => H.real z.re

theorem Clock.compose {A : Op} (H : Clock χ q g) (ha : IsSelfAdjoint A) (s : ℝ) :
    wave (smooth A q) s = cfc (fun z : ℂ => character s (q z.re)) A := by
  rw [← exponential (H.self ha)]
  exact (cfc_comp (character s) (fun z : ℂ => q z.re) A ha.isStarNormal
    (by unfold character; fun_prop)
    (q.continuous.comp Complex.continuous_re).continuousOn).symm

#print axioms Profile.clock
#print axioms Clock.self
#print axioms Clock.compose
end Helmholtz.P1S4Profile
end
