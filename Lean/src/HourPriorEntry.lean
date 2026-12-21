import HourFourth
import HourDBand

/- Bounds for a single medium in (class) are imposed against the constant
   medium, independently of whether that medium is a member of S. -/
noncomputable section
namespace Helmholtz.Nontrapping.PhysicalPrior
open MeasureTheory Filter Helmholtz.Main Helmholtz.HourD
open Helmholtz.Data (Medium Forward)

def vacuum : Medium where
  n := fun _ => 1
  cont := continuous_const
  pos := fun _ => one_pos
  exterior := fun _ _ => rfl
  l2 := 0
  linf := 0
  l2_ae := by simp
  linf_ae := by simp

def Sobolev (s M : ℝ) (u : Medium) : Prop :=
  Integrable (priorDensity s (mediumProfile u vacuum)) ∧
    (∫ ξ, priorDensity s (mediumProfile u vacuum) ξ) ≤ M^2

theorem split_profile (u v : Medium) (ξ : ℂ) :
    mediumProfile u v ξ = mediumProfile u vacuum ξ - mediumProfile v vacuum ξ := by
  have eq : mediumDifference u v = mediumDifference u vacuum - mediumDifference v vacuum := by
    rw [pair_eq,pair_eq u vacuum,pair_eq v vacuum,sub_sub_sub_cancel_right]
  have hu := (Real.fourierIntegral_convergent_iff (turn⁻¹ • chart.symm ξ)).mpr
    (difference_integrable u vacuum)
  have hv := (Real.fourierIntegral_convergent_iff (turn⁻¹ • chart.symm ξ)).mpr
    (difference_integrable v vacuum)
  unfold mediumProfile
  rw [eq,← smul_sub]
  simp only [Real.fourier_eq,Pi.sub_apply,smul_sub]
  rw [integral_sub hu hv,smul_sub]

theorem prior_pair {u v : Medium} {s M : ℝ} (hu : Sobolev s M u) (hv : Sobolev s M v) :
    Integrable (priorDensity s (mediumProfile u v)) ∧
    (∫ ξ, priorDensity s (mediumProfile u v) ξ) ≤ (2*M)^2 := by
  let V := priorDensity s (mediumProfile u v)
  let G := fun ξ => 2*(priorDensity s (mediumProfile u vacuum) ξ +
    priorDensity s (mediumProfile v vacuum) ξ)
  have hG : Integrable G := (hu.1.add hv.1).const_mul 2
  have hle (ξ : ℂ) : V ξ ≤ G ξ := by
    have h (z w : ℂ) : ‖z-w‖^2 ≤ 2*(‖z‖^2+‖w‖^2) := by
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le z w) 2).trans
        (by nlinarith only [sq_nonneg (‖z‖-‖w‖)])
    unfold V G priorDensity density
    rw [split_profile u v]
    exact (mul_le_mul_of_nonneg_left (h _ _) (by unfold weight; positivity)).trans_eq (by ring)
  have hw : Continuous weight := by unfold weight; fun_prop
  have hmeas : Measurable V :=
    (hw.measurable.pow_const _).mul ((profile_continuous u v).norm.measurable.pow_const _)
  have hi : Integrable V := hG.mono_nonneg hmeas.aestronglyMeasurable
    (Eventually.of_forall fun ξ => by unfold V priorDensity density weight; positivity)
    (Eventually.of_forall hle)
  refine ⟨hi,(integral_mono hi hG hle).trans ?_⟩
  unfold G
  rw [integral_const_mul,integral_add hu.1 hv.1]
  nlinarith only [hu.2,hv.2]

variable {S : Set Medium} {F : Forward} {H : Helmholtz.Radial.Profile}
  {k₀ K₀ α M : ℝ}

theorem physical_c11 (hk : 0 < k₀) (hK : k₀ < K₀) (ha : 0 < α) (ha' : α < 1)
    (hM : 0 ≤ M) (hp : ∀ u ∈ S, C11 M u)
    (c : ClassicalFacts H) (g : Geometry S) (f : Acoustic.ForwardProblem S F)
    (r : RadialBlocks S F) :
    WindowConclusion S F k₀ K₀ α 2 (4/5) 2 :=
  windows_c11_from_propositions hk hK ha ha' (P := 3*ballCost M) (M := 2*M)
    (by unfold ballCost; positivity) (by positivity)
    (fun _ hu _ hv => pair_derivative (hp _ hu) (hp _ hv))
    (fun _ hu _ hv => (prior_c11 hM (hp _ hu) (hp _ hv)).1)
    (fun _ hu _ hv => (prior_c11 hM (hp _ hu) (hp _ hv)).2)
    r (ball_windows c g f hk)

theorem physical_h52 (hk : 0 < k₀) (hK : k₀ < K₀) (ha : 0 < α) (ha' : α < 1)
    (hM : 0 ≤ M) (hp : ∀ u ∈ S, Sobolev (5/2) M u)
    (c : ClassicalFacts H) (g : Geometry S) (f : Acoustic.ForwardProblem S F)
    (r : RadialBlocks S F) :
    WindowConclusion S F k₀ K₀ α (5/2) (3/4) (3/2) :=
  windows_h52_from_propositions hk hK ha ha' (P := 2*M) (by positivity)
    (fun _ hu _ hv => (prior_pair (hp _ hu) (hp _ hv)).1)
    (fun _ hu _ hv => (prior_pair (hp _ hu) (hp _ hv)).2)
    r (ball_windows c g f hk)

end Helmholtz.Nontrapping.PhysicalPrior
end
