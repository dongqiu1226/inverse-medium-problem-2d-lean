import Helmholtz.P1S4ActualJets
import Helmholtz.P1S4Global

/-! Lemma 4.2, lines 895–898, C. Obtain full propagation
for compact phase cutoffs from the finite insertion argument,
with no graph-norm assumptions on the localized kernels. -/
noncomputable section
open Set Filter Topology Metric Helmholtz.Data Helmholtz.Interfaces
open Helmholtz.P1S4Reference Helmholtz.P1S4Mean
open scoped ContDiff
namespace Helmholtz.P1S4Global

def Momentum (b : Kernel) : Prop :=
  ∃ K : Set Plane, IsCompact K ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
    ∀ z ∈ tsupport (b h), z.2 ∈ K

theorem phase_radius {b : Kernel} {B : ℝ → Op} (hb : Cutoff b B) (hm : Momentum b) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), Local b 0 d h := by
  obtain ⟨K,hk,h₁⟩ := hb.1
  obtain ⟨L,hl,h₂⟩ := hm
  obtain ⟨R,hR⟩ := (hk.prod hl).exists_bound_of_continuousOn continuous_id.continuousOn
  refine ⟨|R|+1,by positivity,?_⟩
  filter_upwards [h₁,h₂] with h h₃ h₄ z hz
  rw [dist_zero_right]
  exact (hR z ⟨h₃.2 z hz,h₄ z hz⟩).trans ((le_abs_self _).trans
    (le_add_of_nonneg_right zero_le_one))

theorem both {b c : Kernel} {B D : ℝ → Op} (hb : Cutoff b B) (hd : Cutoff c D)
    (h₁ : Momentum b) (h₂ : Momentum c) :
    ∃ d : ℝ, 0 < d ∧ (∀ᶠ h in 𝓝[>] (0:ℝ), Local b 0 d h) ∧
      (∀ᶠ h in 𝓝[>] (0:ℝ), Local c 0 d h) := by
  obtain ⟨r,hr,hr'⟩ := phase_radius hb h₁
  obtain ⟨s,_,hs'⟩ := phase_radius hd h₂
  exact ⟨max r s,hr.trans_le (le_max_left _ _),
    hr'.mono (fun _ h z hz => (h z hz).trans (le_max_left _ _)),
    hs'.mono (fun _ h z hz => (h z hz).trans (le_max_right _ _))⟩

theorem compact_bounds (m : ℝ → Plane → ℝ) (hs : Smoothing m) (hu : LimitUniqueness m)
    (Ψ : ℝ → ℝ → Pair → Pair)
    (hΨ : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (m h) z (fun t => Ψ h t z))
    {b c : Kernel} {B D : ℝ → Op} (hb : Cutoff b B) (hd : Cutoff c D)
    (h₁ : Momentum b) (h₂ : Momentum c) (χ : ℝ → ℝ) (A : ℝ → ℝ → Op) {T ε : ℝ}
    (hT : 0 ≤ T) (he : 0 < ε) (hcharts : Charts m Ψ b c χ (localized B D A) T ε)
    (U W : ℝ → ℝ → Pair → ℂ) (S : Set Pair)
    (ha : ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t, |t| ≤ T → ‖A h t‖ ≤ C)
    (hw : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t, |t| ≤ T →
      Continuous (W h t) ∧ Represents (localized B D A h t) (W h t))
    (hun : ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t, |t| ≤ T →
      ∀ x, ‖U h t x‖ ≤ C/h^2) :
    PropagationBounds U W (separatedAt m Ψ b c χ ε) S T := by
  obtain ⟨d,_,hl,hr⟩ := both hb hd h₁ h₂
  have H : PairData T d 0 0 b c B D A W := ⟨hb,hd,hl,hr,ha,hw⟩
  exact H.propagation (rapid m hs hu Ψ hΨ b c χ _ hT he hcharts) S hun

#print axioms phase_radius
#print axioms both
#print axioms compact_bounds
end Helmholtz.P1S4Global
end
