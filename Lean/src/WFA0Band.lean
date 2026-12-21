import WFA0Rows

/-! Lemma 4.2. Choose the static band only at spatial endpoints.
The cutoff on each compact momentum side is left unchanged. -/
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Embed Helmholtz.P1S4Calculus
open Helmholtz.P1S4Mean Helmholtz.P1S4Global Helmholtz.P1S4Resolvent Helmholtz.P1S4Profile
open Helmholtz.P1S4Sandwich
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.WFA0

theorem band {χ η : ℝ → ℝ} (H : Profile χ) (G : Profile η)
    (he : ∀ t ∈ tsupport χ, η t = 1) (J : Op) (h t : ℝ) :
    propagator J η h 0 * propagator J χ h t = propagator J χ h t := by
  rw [propagator,propagator,← cfc_mul _ _ _
    (continuous_time G.smooth.continuous G.compact G.positive h 0).continuousOn
    (continuous_time H.smooth.continuous H.compact H.positive h t).continuousOn]
  refine cfc_congr fun z _ => ?_
  by_cases hχ : χ (energy z) = 0
  · simp [time,hχ]
  simp [time,he _ (subset_tsupport χ hχ)]

theorem endpoint {m : ℝ → Plane → ℝ} {χ η : ℝ → ℝ} (H : Profile χ) (G : Profile η)
    (he : ∀ t ∈ tsupport χ, η t = 1)
    (hr : Rows (fun h => operator m η h 0))
    {b : Kernel} {B : ℝ → Op} (hb : Cutoff b B) :
    ∃ F, Rows F ∧ ∀ h t, F h * operator m χ h t = B h * operator m χ h t := by
  rcases hb.2.2 with h|h
  · obtain ⟨_,_,hl⟩ := phase_radius hb h.1
    exact ⟨B,realizations hb hl,fun _ _ => rfl⟩
  refine ⟨_,spatial_rows hb h hr,fun h t => ?_⟩
  change B h * operator m η h 0 * operator m χ h t = _
  rw [mul_assoc,operator,operator,band H G he]

theorem replace_both {m : ℝ → Plane → ℝ} {χ : ℝ → ℝ} {F G B D : ℝ → Op}
    (hf : ∀ h t, F h * operator m χ h t = B h * operator m χ h t)
    (hg : ∀ h t, G h * operator m χ h t = D h * operator m χ h t) :
    localized F G (operator m χ) = localized B D (operator m χ) := by
  funext h t
  have he := congrArg (fun A : Op => A†) (hg h (-t))
  change (G h * operator m χ h (-t))† = (D h * operator m χ h (-t))† at he
  simp only [← star_eq_adjoint,star_mul] at he
  simp only [star_eq_adjoint,operator,P1S4Local.wave_adjoint] at he
  change operator m χ h t * (G h)† = operator m χ h t * (D h)† at he
  change F h * (operator m χ h t * (G h)†) = B h * (operator m χ h t * (D h)†)
  rw [he,← mul_assoc,hf,mul_assoc]

theorem row_kernel {F G : ℝ → Op} (hf : Rows F) (hg : Rows G) (A : ℝ → ℝ → Op) :
    ∃ W : ℝ → ℝ → Pair → ℂ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t,
      ContDiff ℝ ∞ (W h t) ∧ Represents (localized F G A h t) (W h t) := by
  obtain ⟨_,_,h₁⟩ := hf 0
  obtain ⟨_,_,h₂⟩ := hg 0
  refine P1S4Resolvent.select (P:=fun h (W : ℝ → Pair → ℂ) => ∀ t,
    ContDiff ℝ ∞ (W t) ∧ Represents (localized F G A h t) (W t)) ?_
  filter_upwards [h₁,h₂] with h hu hv
  obtain ⟨u,hu,_⟩ := hu
  obtain ⟨v,hv,_⟩ := hv
  exact ⟨fun t => kernel (A h t) u v,fun t => ⟨smooth_kernel hu hv _,actual hu hv _⟩⟩

theorem jets {F G : ℝ → Op} (hf : Rows F) (hg : Rows G)
    {A : ℝ → ℝ → Op} {T : ℝ} {W : ℝ → ℝ → Pair → ℂ}
    (hm : ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t, |t| ≤ T → ‖A h t‖ ≤ C)
    (hw : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t,
      ContDiff ℝ ∞ (W h t) ∧ Represents (localized F G A h t) (W h t)) : Jets W T := by
  refine ⟨hw.mono fun _ H t _ => (H t).1,?_⟩
  intro j
  obtain ⟨E,hE,h₁⟩ := hf j
  obtain ⟨L,hL,h₂⟩ := hg j
  obtain ⟨C,hC,h₃⟩ := hm
  have hc : 0 ≤ comb j := by unfold comb; positivity
  refine ⟨j+2,1+C*comb j*(E*L),by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,h₁,h₂,hw,h₃] with h hh hu hv hW hA t ht x
  have hp : 0 < h := hh
  obtain ⟨u,hu,h₄⟩ := hu
  obtain ⟨v,hv,h₅⟩ := hv
  rw [identify hu hv (hW t).1.continuous (hW t).2]
  refine (derivative_bound hu.smooth hv.smooth (A h t) hp hE j h₄ h₅ x).trans ?_
  refine (mul_le_mul_of_nonneg_right (hA t ht) (by positivity)).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

#print axioms band
#print axioms endpoint
#print axioms replace_both
#print axioms row_kernel
#print axioms jets
end Helmholtz.WFA0
end
