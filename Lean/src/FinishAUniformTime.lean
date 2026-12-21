import FinishAClock
import NextA2Physical

/-! Lemma 4.3 in the local L² topology. The real order and error
constant are chosen only after the open neighborhood and the clock.
The off-band estimate does not require any localization of either
input. The smaller of any two test disks embeds in the common disk. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc
open Set MeasureTheory Filter
open scoped Topology
open Helmholtz.Data (Medium)
open Helmholtz.HourD (Operators)
open Helmholtz.Paper.SmoothRows (smoothAt)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Helmholtz.P1S4Profile (Profile)
variable {S : Set Medium} {G U : Set Coeff} {l u L S₀ K k₀ d : ℝ}
    {μ : Measure Plane} [IsProbabilityMeasure μ]
    {Y : Radial.Profile} {D : Operators} {χ : ℝ → ℝ}

theorem Experiment.lemma_4_3 (E : Experiment S G U μ Y D l u L S₀ K k₀ d)
    (H : Profile χ) (r : ℝ) :
    ∃ (a b T : ℝ) (ω : ℝ → ℝ), a < b ∧ Energy χ a b ∧ Clock ω T ∧
      (∀ t, |t| ≤ r → ω t = 1) ∧
      ∀ N : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ v : S,
        OnDisks D S₀ a b χ ω h N C (smoothAt μ v.val.n h) := by
  obtain ⟨ϑ,a,b,_,hab,e,_,_⟩ := Early.energy_band H
  obtain ⟨T,ω,c,he,hr⟩ := clock_for E.reference E.physics.spectral E.finite
    E.escape E.physics.radius e r
  refine ⟨a,b,T,ω,hab,e,c,he,?_⟩
  intro N
  let goal (v : S) (h C : ℝ) := OnDisks D S₀ a b χ ω h N C (smoothAt μ v.val.n h)
  have hp : ∃ c : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ C : ℝ, c ≤ C → ∀ v : S, goal v h C := by
    apply E.co.uniform_sample E.flight.unit goal
    intro σ w hw _
    obtain ⟨M⟩ := E.flight.motion σ
    obtain ⟨X⟩ := hr M.motion d (M.family.and (M.admitted.mono (fun _ h => h.1)))
    exact time_disks E.physics e c X M.motion.smooth M.admitted N
  obtain ⟨C,hC⟩ := hp
  exact ⟨max C 0,le_max_right _ _,hC.mono fun _ h => h _ (le_max_left _ _)⟩

#print axioms Experiment.lemma_4_3
end Helmholtz.Nontrapping.ShellGain.Arc
end
