import Helmholtz.P1S4CFC

/-! Lemmas 4.2 and 4.4, C. Enlarge a compact positive energy
cutoff and transfer smooth spectral profiles to the bounded
resolvent variable. The latter profiles are genuine Schwartz maps. -/
noncomputable section
open Set Filter Topology Metric Helmholtz.P1S4Calculus
open scoped ContDiff SchwartzMap
namespace Helmholtz.P1S4Profile

structure Profile (χ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ
  positive : tsupport χ ⊆ Ioi 0

variable {χ : ℝ → ℝ}

theorem Profile.enlarge (H : Profile χ) :
    ∃ η : ℝ → ℝ, Profile η ∧ ∀ E ∈ tsupport χ, η E = 1 := by
  let K := tsupport χ ∪ ({1} : Set ℝ)
  have hk : IsCompact K := H.compact.union isCompact_singleton
  have ho : (1:ℝ) ∈ K := Or.inr rfl
  obtain ⟨a,ha,h₁⟩ := hk.exists_isLeast ⟨1,ho⟩
  obtain ⟨b,_,h₂⟩ := hk.exists_isGreatest ⟨1,ho⟩
  have hp : 0 < a := by
    rcases ha with ha|ha
    · exact H.positive ha
    · exact (show a = 1 from ha) ▸ zero_lt_one
  have hl : a ≤ 1 := h₁ ho
  have hu : 1 ≤ b := h₂ ho
  let ψ : ContDiffBump b := ⟨b - a/2,b - a/4,by linarith,by linarith⟩
  have hs : tsupport (ψ : ℝ → ℝ) ⊆ Ici (a/4) := by
    apply closure_minimal _ isClosed_Ici
    intro x hx
    by_contra hn
    apply hx
    apply ψ.zero_of_le_dist
    rw [Real.dist_eq]
    change b - a/4 ≤ |x-b|
    have he : ¬ a/4 ≤ x := hn
    linarith [neg_le_abs (x-b)]
  refine ⟨ψ,⟨ψ.contDiff,ψ.hasCompactSupport,
    hs.trans (Ici_subset_Ioi.mpr (by positivity))⟩,?_⟩
  intro E he
  have hm : E ∈ K := Or.inl he
  apply ψ.one_of_mem_closedBall
  rw [mem_closedBall,Real.dist_eq,abs_le]
  change -(b - a/2) ≤ E-b ∧ E-b ≤ b-a/2
  constructor <;> linarith [h₁ hm,h₂ hm]

theorem Profile.schwartz (H : Profile χ) :
    ∃ g : 𝓢(ℝ,ℂ), ∀ r : ℝ, g r = (χ (r⁻¹-1):ℂ) := by
  let f := fun r : ℝ => (χ (r⁻¹-1):ℂ)
  have h₁ : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=(0:ℝ)) (b:=1))
    intro r hr
    have he : χ (r⁻¹-1) ≠ 0 := by
      intro h
      exact hr (by simp [f,h])
    have ht : 0 < r⁻¹-1 := H.positive (subset_tsupport _ he)
    have hp : 0 < r := inv_pos.mp (by linarith)
    have hl : r < 1 := (one_lt_inv₀ hp).mp (by linarith)
    exact ⟨hp.le,hl.le⟩
  have h₂ : ContDiff ℝ ∞ f := by
    apply contDiff_iff_contDiffAt.mpr
    intro r
    by_cases hr : r = 0
    · subst r
      have h₃ := (Complex.continuous_ofReal.continuousAt (x:=0)).eventually
        (vanishes H.compact H.positive (z:=(0:ℂ)) rfl)
      apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
      filter_upwards [h₃] with t ht
      simp only [energy,Complex.ofReal_re] at ht
      simp [f,ht]
    · unfold f
      exact Complex.ofRealCLM.contDiff.contDiffAt.comp r
        (H.smooth.contDiffAt.comp r (show ContDiffAt ℝ ∞ (fun x : ℝ => x⁻¹-1) r by fun_prop))
  exact ⟨h₁.toSchwartzMap h₂,fun _ => rfl⟩

#print axioms Profile.enlarge
#print axioms Profile.schwartz
end Helmholtz.P1S4Profile
end
