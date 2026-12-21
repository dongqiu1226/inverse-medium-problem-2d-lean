import InxRegularity

/-!
Paper Lemma 5.8, TeX 2035–2061. Both signs use the same b, N and k.
The measured data range over the complete real interval [k₋,K].
The fixed escape time 4R, constants in the coefficient norms and the
separation factor are chosen before the frequency window and noise.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ContDiff

namespace Helmholtz.Optimality.AngularParity.Disk.LogTail
open Helmholtz.Concentration Helmholtz.Radial

def samples (N : ℕ) (b s : ℝ) := signedMedium N (b/(N:ℝ)^s)

/-- All inequalities hold for the nonlinear volume solution. The
classical ingredients concern a radial fundamental solution on the
positive axis and the Fourier transform of arbitrary test functions.
No estimate for these samples is among the input hypotheses. -/
theorem tail (hp : AxisPlancherel) {H : Profile} (d : Relations H) (h : Nicholson H)
    (hLimit : Tendsto (normalizedRadial H) atTop (𝓝 hankelLead))
    {k₀ K₀ : ℝ} (hk₀ : 0 < k₀) (hk : k₀ < K₀)
    {s β ε : ℝ} (l : ℕ) (hs : 2 ≤ s) (hβ : 0 < β) (hu : β ≤ 1) (he : 0 < ε) :
    ∃ b c : ℝ, 0 < b ∧ 0 < c ∧
    (∀ N : ℕ, 1 ≤ N → ∀ i, Regular l β ε s (samples N b s i)) ∧
    ∀ K : ℝ, K₀ ≤ K → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∃ N : ℕ, 1 ≤ N ∧
      (∀ i, basicGeometry (samples N b s i) ∧ Regular l β ε s (samples N b s i)) ∧
      c * (radiusQ K δ)^(-s) ≤
        Real.sqrt (∫ z : Plane, (samples N b s false z - samples N b s true z)^2) ∧
      (∃ F, windowData H k₀ K N (b/(N:ℝ)^s) F) ∧
      ∀ F, windowData H k₀ K N (b/(N:ℝ)^s) F → maxError k₀ K F ≤ δ := by
  obtain ⟨B,hB,hdata⟩ := calibrated d h hLimit hk₀ hk
  obtain ⟨A,hA,hreg⟩ := bounded_amplitudes hp l hs hβ hu he
  let b := min A B
  have hb : 0 < b := lt_min hA hB
  have hb' : |b| ≤ A := (abs_of_pos hb).le.trans (min_le_left _ _)
  obtain ⟨c,hc,hq⟩ := hdata b hb (min_le_right _ _) s hs
  refine ⟨b,c,hb,hc,hreg b hb',?_⟩
  intro K hK δ hδ hδ'
  let N := orderN K₀ B (logConstant k₀ B) K δ
  obtain ⟨hN,hgeo,hgap,hF,hmax⟩ := hq K hK δ hδ hδ'
  exact ⟨N,hN,fun i ↦ ⟨hgeo i,hreg b hb' N hN i⟩,hgap,hF,hmax⟩

/-- Directly retain the small class and the L² separation on the
same pair used to test Theorem 1.2. -/
theorem simple_tail (hp : AxisPlancherel) {H : Profile} (d : Relations H)
    (h : Nicholson H) (hLimit : Tendsto (normalizedRadial H) atTop (𝓝 hankelLead))
    {k₀ K₀ : ℝ} (hk₀ : 0 < k₀) (hk : k₀ < K₀) {l : ℕ} {β ε : ℝ}
    (hs : 5 ≤ (l:ℝ)+β) (hβ : 0 < β) (hu : β ≤ 1) (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ K : ℝ, K₀ ≤ K → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∃ N : ℕ, 1 ≤ N ∧ ∃ a : ℝ, (∀ i, SmallClass l β ε (signedMedium N a i)) ∧
      c * (radiusQ K δ)^(-((l:ℝ)+β)) ≤ separation N a ∧
      (∃ F, windowData H k₀ K N a F) ∧
      ∀ F, windowData H k₀ K N a F → maxError k₀ K F ≤ δ := by
  obtain ⟨b,c,_,hc,_,hmain⟩ :=
    tail hp d h hLimit hk₀ hk l (by linarith : 2 ≤ (l:ℝ)+β) hβ hu he
  refine ⟨c,hc,?_⟩
  intro K hK δ hδ hδ'
  obtain ⟨N,hN,hreg,hgap,hF⟩ := hmain K hK δ hδ hδ'
  exact ⟨N,hN,b/(N:ℝ)^((l:ℝ)+β),fun i ↦ (hreg i).2.2.2.2.1 rfl,hgap,hF⟩

#print axioms tail
#print axioms simple_tail

end Helmholtz.Optimality.AngularParity.Disk.LogTail
end
