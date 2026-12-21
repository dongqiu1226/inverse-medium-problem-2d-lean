import InxRadius

/-!
Lemma 5.8, TeX 2035–2061, and the exact definition of Q at 184–188.
For every K and δ the two real coefficients are fixed before the
continuous frequency k. The calibration uses arc length for both
arguments of the nonlinear far field, including the supremum at K.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace Helmholtz.Optimality.AngularParity.Disk.LogTail
open Helmholtz.Radial Helmholtz.Simple.CircularData Helmholtz.Concentration

abbrev FrequencyData := ℝ → Bool → ℝ → ℝ → ℂ

def maxError (k₀ K : ℝ) (F : FrequencyData) :=
  sSup ((fun k ↦ arcError (F k)) '' Icc k₀ K)

def windowData (H : Profile) (k₀ K : ℝ) (N : ℕ) (a : ℝ)
    (F : FrequencyData) : Prop :=
  ∀ k ∈ Icc k₀ K, measured H k N a (F k)

theorem max_le {k₀ K δ : ℝ} (hk : k₀ ≤ K) {F : FrequencyData}
    (h : ∀ k ∈ Icc k₀ K, arcError (F k) ≤ δ) : maxError k₀ K F ≤ δ := by
  refine csSup_le (Set.Nonempty.image _ (nonempty_Icc.mpr hk)) ?_
  rintro _ ⟨k,hk,rfl⟩
  exact h k hk

theorem data_on_window {H : Profile} (d : Relations H) (h : Nicholson H)
    (hLimit : Tendsto (normalizedRadial H) atTop (𝓝 hankelLead))
    {B : ℝ} (hB : 0 ≤ B) {k₀ K₀ K δ : ℝ}
    (hk₀ : 0 < k₀) (hk : k₀ < K₀) (hK : K₀ ≤ K) (hδ : 0 < δ)
    {s b : ℝ} (hs : 2 ≤ s) (hb : |b| ≤ B) :
    let N := orderN K₀ B (logConstant k₀ B) K δ
    let a := b/(N:ℝ)^s
    (∃ F, windowData H k₀ K N a F) ∧
    ∀ F, windowData H k₀ K N a F → maxError k₀ K F ≤ δ := by
  let C := logConstant k₀ B
  let N := orderN K₀ B C K δ
  have h₀ := hk₀.trans hk
  obtain ⟨hN,hlarge,hwide,_⟩ := cutoff_order h₀ hK hδ B C
  have hk' := (large_ratio (h₀.trans_le hK) hwide).2.2.1
  constructor
  · have hex (k : ℝ) (hp : k ∈ Icc k₀ K) :
        ∃ F, measured H k N (b/(N:ℝ)^s) F :=
      (unique_measurement d h hLimit hB hN hlarge hs hb
        (hk₀.trans_le hp.1) (hp.2.trans hk')).exists
    classical
    let F (k : ℝ) := if h : k ∈ Icc k₀ K then Classical.choose (hex k h) else 0
    refine ⟨F,?_⟩
    intro k hp
    unfold F
    rw [dif_pos hp]
    exact Classical.choose_spec (hex k hp)
  · intro F hF
    refine max_le (hk.le.trans hK) ?_
    intro k hp
    exact (measured_log d h hLimit hB hN hlarge hs hb hk₀ hp.1 hp.2 hwide (hF k hp)).trans
      (loss_absorbed h₀ hK hδ B C)

def separation (N : ℕ) (a : ℝ) :=
  Real.sqrt (∫ z : Plane, (signedMedium N a false z - signedMedium N a true z)^2)

theorem energy_to_gap {N : ℕ} (hN : 1 ≤ N) {b E : ℝ} (hb : 0 < b) (he : 0 < E)
    {s : ℝ}
    (h : (∫ z : Plane,
      (signedMedium N (b/(N:ℝ)^s) false z - signedMedium N (b/(N:ℝ)^s) true z)^2) =
       4*(b/(N:ℝ)^s)^2*E) :
    separation N (b/(N:ℝ)^s) = 2*b*Real.sqrt E * (N:ℝ)^(-s) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from hN)
  rw [separation,h,Real.sqrt_mul (by positivity),Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by positivity),Real.rpow_neg hn.le]
  rw [show Real.sqrt 4 = 2 by norm_num]
  ring

/-- b can be made as small as required by a further a priori bound.
It and all constants in the right-hand side precede K and δ. -/
theorem calibrated {H : Profile} (d : Relations H) (h : Nicholson H)
    (hLimit : Tendsto (normalizedRadial H) atTop (𝓝 hankelLead))
    {k₀ K₀ : ℝ} (hk₀ : 0 < k₀) (hk : k₀ < K₀) :
    ∃ B : ℝ, 0 < B ∧ ∀ b : ℝ, 0 < b → b ≤ B → ∀ s : ℝ, 2 ≤ s →
      ∃ c : ℝ, 0 < c ∧ ∀ K : ℝ, K₀ ≤ K → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      let N := orderN K₀ B (logConstant k₀ B) K δ
      let a := b/(N:ℝ)^s
      1 ≤ N ∧ (∀ i, basicGeometry (signedMedium N a i)) ∧
      c * (radiusQ K δ)^(-s) ≤ separation N a ∧
      (∃ F, windowData H k₀ K N a F) ∧
      ∀ F, windowData H k₀ K N a F → maxError k₀ K F ≤ δ := by
  obtain ⟨B,E,hB,hE,hpair⟩ := pair_admissible
  refine ⟨B,hB,?_⟩
  intro b hb hb' s hs
  have hab : |b| ≤ B := (abs_of_pos hb).le.trans hb'
  let C := logConstant k₀ B
  have h₀ := hk₀.trans hk
  have hh := choice_pos h₀ B C
  let c := 2*b*Real.sqrt E * (choice K₀ B C + K₀⁻¹)^(-s)
  refine ⟨c,by unfold c; positivity,?_⟩
  intro K hK δ hδ _
  let N := orderN K₀ B C K δ
  obtain ⟨hN,_,_,_⟩ := cutoff_order h₀ hK hδ B C
  obtain ⟨hgeo,he⟩ := hpair N hN s hs b hab
  refine ⟨hN,hgeo,?_,data_on_window d h hLimit hB.le hk₀ hk hK hδ hs hab⟩
  rw [energy_to_gap hN hb hE he]
  unfold c
  rw [mul_assoc (2*b*Real.sqrt E)]
  exact mul_le_mul_of_nonneg_left
    (order_power h₀ hK hδ B C (by linarith : 0 ≤ s)) (by positivity)

#print axioms max_le
#print axioms data_on_window
#print axioms energy_to_gap
#print axioms calibrated

end Helmholtz.Optimality.AngularParity.Disk.LogTail
end
