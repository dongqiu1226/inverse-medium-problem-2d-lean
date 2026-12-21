import InxLippmann

/-!
TeX 2035–2061. The constants, samples and choice of N are unchanged
when the full-plane outgoing map is used. Both the pointwise bound
on the continuous window and its supremum are retained. In particular
the upper estimate cannot arise from an unbounded real supremum.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace Helmholtz.Direct.Acoustic
open Helmholtz.Direct.Cut Helmholtz.Radial
open Helmholtz.Optimality.AngularParity.Disk
open Helmholtz.Optimality.AngularParity.Disk.LogTail

def distanceL2 (n m : Medium) := Real.sqrt (∫ z : Plane, (n z-m z)^2)

/-- Samples are selected before the particular realization of the
physical forward map. The interval retains both endpoints. -/
theorem physical_tail (hp : AxisPlancherel) {H : Profile} (d : Relations H)
    (h : Nicholson H) (hLimit : Tendsto (normalizedRadial H) atTop (𝓝 hankelLead))
    (hsrc : SourceFormula H) {k₀ K₀ : ℝ} (hk₀ : 0 < k₀) (hk : k₀ < K₀)
    {s β ε : ℝ} (l : ℕ) (hs : 2 ≤ s) (hβ : 0 < β) (hu : β ≤ 1) (he : 0 < ε) :
    ∃ b c : ℝ, 0 < b ∧ 0 < c ∧
    (∀ N : ℕ, 1 ≤ N → ∀ i, Regular l β ε s (samples N b s i)) ∧
    ∀ K : ℝ, K₀ ≤ K → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∃ N : ℕ, 1 ≤ N ∧
      (∀ i, basicGeometry (samples N b s i) ∧ Regular l β ε s (samples N b s i)) ∧
      c*(radiusQ K δ)^(-s) ≤ distanceL2 (samples N b s false) (samples N b s true) ∧
      ∀ F : Forward, Realizes F →
        (∀ k ∈ Icc k₀ K, error F (samples N b s false) (samples N b s true) k ≤ δ) ∧
        Delta F (samples N b s false) (samples N b s true) k₀ K ≤ δ := by
  obtain ⟨B,E,hB,hE,hpair⟩ := pair_admissible
  obtain ⟨A,hA,hreg⟩ := bounded_amplitudes hp l hs hβ hu he
  let b := min A B
  have hb : 0 < b := lt_min hA hB
  have hbA : |b| ≤ A := (abs_of_pos hb).le.trans (min_le_left _ _)
  have hbB : |b| ≤ B := (abs_of_pos hb).le.trans (min_le_right _ _)
  let C := logConstant k₀ B
  have h₀ := hk₀.trans hk
  have hh := choice_pos h₀ B C
  let c := 2*b*Real.sqrt E * (choice K₀ B C + K₀⁻¹)^(-s)
  refine ⟨b,c,hb,by unfold c; positivity,hreg b hbA,?_⟩
  intro K hK δ hδ _
  let N := orderN K₀ B C K δ
  let a := b/(N:ℝ)^s
  obtain ⟨hN,hlarge,hwide,_⟩ := cutoff_order h₀ hK hδ B C
  obtain ⟨hgeo,hen⟩ := hpair N hN s hs b hbB
  refine ⟨N,hN,fun i ↦ ⟨hgeo i,hreg b hbA N hN i⟩,?_,?_⟩
  · change c*(radiusQ K δ)^(-s) ≤ separation N (b/(N:ℝ)^s)
    rw [energy_to_gap hN hb hE hen]
    unfold c
    rw [mul_assoc (2*b*Real.sqrt E)]
    exact mul_le_mul_of_nonneg_left
      (order_power h₀ hK hδ B C (by linarith : 0 ≤ s)) (by positivity)
  · intro F hF
    have hw : windowData H k₀ K N a (dataPair F N a) :=
      physical_window hsrc hF hgeo hk₀
    have hbound (k : ℝ) (hki : k ∈ Icc k₀ K) : arcError (dataPair F N a k) ≤ δ :=
      (measured_log d h hLimit hB.le hN hlarge hs hbB hk₀ hki.1 hki.2 hwide
        (hw k hki)).trans (loss_absorbed h₀ hK hδ B C)
    constructor
    · intro k hki
      unfold samples
      rw [error_eq]
      exact hbound k hki
    · unfold samples
      rw [delta_eq]
      exact Helmholtz.Optimality.AngularParity.Disk.LogTail.max_le
        (F := dataPair F N a) (hk.le.trans hK) hbound

/-- A single actual choice of the entire outgoing map, with every
other realization agreeing on every smooth medium, is supplied
before K and δ. -/
theorem simple_data (hw : Wellposed) (hp : AxisPlancherel) {H : Profile}
    (d : Relations H) (h : Nicholson H)
    (hLimit : Tendsto (normalizedRadial H) atTop (𝓝 hankelLead)) (hsrc : SourceFormula H)
    {k₀ K₀ : ℝ} (hk₀ : 0 < k₀) (hk : k₀ < K₀)
    {l : ℕ} {β ε : ℝ} (hs : 5 ≤ (l:ℝ)+β) (hβ : 0 < β) (hu : β ≤ 1) (he : 0 < ε) :
    ∃ F : Forward, Realizes F ∧
    (∀ G : Forward, Realizes G → ∀ n : Medium, SmoothMedium n →
      ∀ k : ℝ, 0 < k → F n k = G n k) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ K : ℝ, K₀ ≤ K → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∃ n m : Medium, SmallClass l β ε n ∧ SmallClass l β ε m ∧
      c*(radiusQ K δ)^(-((l:ℝ)+β)) ≤ distanceL2 n m ∧
      (∀ k ∈ Icc k₀ K, error F n m k ≤ δ) ∧ Delta F n m k₀ K ≤ δ := by
  obtain ⟨F,hF⟩ := forward_exists hw
  obtain ⟨b,c,_,hc,_,hmain⟩ := physical_tail hp d h hLimit hsrc hk₀ hk l
    (by linarith : 2 ≤ (l:ℝ)+β) hβ hu he
  refine ⟨F,hF,fun _ hG _ hn _ hk' ↦ forward_unique hw hF hG hn hk',c,hc,?_⟩
  intro K hK δ hδ hδ'
  obtain ⟨N,_,hreg,hgap,hdata⟩ := hmain K hK δ hδ hδ'
  exact ⟨samples N b ((l:ℝ)+β) false,samples N b ((l:ℝ)+β) true,
    (hreg false).2.2.2.2.1 rfl,(hreg true).2.2.2.2.1 rfl,hgap,hdata F hF⟩

#print axioms physical_tail
#print axioms simple_data

end Helmholtz.Direct.Acoustic
end
