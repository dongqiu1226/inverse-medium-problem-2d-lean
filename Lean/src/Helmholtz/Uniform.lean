import Helmholtz.ProfileIdentity
import Helmholtz.MainStability

/-! Theorem 1.1, with the canonical angular Fourier transform and the
supremum over the actual closed frequency window. Constants precede
the medium pair, tolerance, and both endpoints. The two analytic branches
are hypotheses at this stage, not consequences of nontrapping in this file. -/
noncomputable section
open Set MeasureTheory Helmholtz.Data Helmholtz.Nontrapping Helmholtz.Continuation
open Helmholtz2D.Radius

namespace Helmholtz.Main

structure SpectralFamily (S : Set Medium) (F : Forward) (b : ℕ)
    (s k₀ K₀ α σ P c H β C : ℝ) : Prop where
  σpos : 0 < σ
  nonneg : 0 ≤ P
  inner_pos : 0 < c
  inner_le : c ≤ 1
  threshold : 1 < β
  budget : 2 ≤ H
  prior_cost : P * c ^ (-s) ≤ H
  inversion_nonneg : 0 ≤ C
  inversion_cost : C * (2 * Real.sqrt Real.pi + 1) ≤ H
  energy : ∀ a ∈ S, ∀ z ∈ S, energyError a z ≤ H
  uniform : ∀ a ∈ S, ∀ z ∈ S, uniformError a z ≤ H
  integrable : ∀ a ∈ S, ∀ z ∈ S, Integrable (priorDensity s (mediumProfile a z))
  prior : ∀ a ∈ S, ∀ z ∈ S, (∫ x, priorDensity s (mediumProfile a z) x) ≤ P ^ 2
  inversion : ∀ a ∈ S, ∀ z ∈ S, ∀ Q : ℝ, 0 < Q →
    InversionInput (mediumProfile a z) b c Q C (uniformError a z)
  continuation : ∀ a ∈ S, ∀ z ∈ S, ∀ K κ δ : ℝ, validWindow k₀ K₀ α K κ →
    0 < δ → onSet F (Icc κ K) δ a z →
    let Q := radius K δ
    1 ≤ Q → β*K ≤ Q → ∃ A d : ℝ, 0 ≤ A ∧ 0 < d ∧
      halfBall (angularFourier (diskContrast a z)) (2*c*Q) ≤ A * Real.exp (-(d*Q)) ∧
      A * (3/d)^3 + P * (2*c) ^ (-(s + 1/2)) ≤ H
  real_band : ∀ a ∈ S, ∀ z ∈ S, ∀ K κ δ : ℝ, validWindow k₀ K₀ α K κ →
    0 < δ → onSet F (Icc κ K) δ a z →
    let Q := radius K δ
    let D := penalty σ κ k₀ δ
    1 ≤ Q → Q < β*K → ∃ J d N n : ℕ,
      (∀ j : ℕ, (2:ℝ)^j ≤ c*Q → j + 5*d ≤ N) ∧
      Nonempty (SpectralDirect (mediumProfile a z) s c H K β D J d N n)

def UniformInputs (S : Set Medium) (F : Forward) (b : ℕ) (s k₀ K₀ : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∃ σ P c H β C : ℝ, SpectralFamily S F b s k₀ K₀ α σ P c H β C

def WindowConclusion (S : Set Medium) (F : Forward) (k₀ K₀ α s r q : ℝ) : Prop :=
  ∃ σ : ℝ, 0 < σ ∧ ∃ C : ℝ, 0 < C ∧ ∀ a ∈ S, ∀ z ∈ S, ∀ K κ δ : ℝ,
    validWindow k₀ K₀ α K κ → 0 < δ → BddAbove (mismatch F a z '' Icc κ K) →
    maximum (mismatch F a z) (Icc κ K) ≤ δ →
    energyError a z ≤ C * (penalty σ κ k₀ δ + radius K δ ^ (-s)) ∧
    uniformError a z ≤ C * (penalty σ κ k₀ δ ^ r + radius K δ ^ (-q))

variable {S : Set Medium} {F : Forward} {b : ℕ} {s k₀ K₀ α : ℝ}

theorem spectral_uniform (hk : 0 < k₀) (hK : k₀ < K₀)
    (hs : (b : ℝ)/2 ≤ s) (hs' : s ≤ 5/2) (hi : UniformInputs S F b s k₀ K₀)
    (hα : 0 < α) (hα' : α < 1) :
    ∃ σ : ℝ, 0 < σ ∧ stabilityStatement S F k₀ K₀ α σ s ((b : ℝ) / ((b : ℝ) + 1)) ((b : ℝ)/2) := by
  obtain ⟨σ, P, c, H, β, C, h⟩ := hi α hα hα'
  have hH : 1 ≤ H := le_trans (by norm_num : (1:ℝ) ≤ 2) h.budget
  refine ⟨σ, h.σpos, rateCost c H b, cost_pos c hH b, ?_⟩
  intro a ha z hz K κ δ hw hd he
  have hpos := (hk.trans hK).trans_le hw.1
  have hq := radius_ge hpos hd
  exact medium_stability (a := a) (z := z) hs hs' h.nonneg h.inner_pos h.inner_le
    hpos h.threshold hq (penalty_pos hd) h.budget h.prior_cost h.inversion_nonneg
    h.inversion_cost (h.energy a ha z hz) (h.uniform a ha z hz)
    (h.integrable a ha z hz) (h.prior a ha z hz)
    (h.inversion a ha z hz _ (hpos.trans_le hq))
    (by simpa only [disk_profile] using h.continuation a ha z hz K κ δ hw hd he)
    (h.real_band a ha z hz K κ δ hw hd he)

theorem spectral_windows (hk : 0 < k₀) (hK : k₀ < K₀)
    (hs : (b : ℝ)/2 ≤ s) (hs' : s ≤ 5/2) (hi : UniformInputs S F b s k₀ K₀)
    (hα : 0 < α) (hα' : α < 1) :
    WindowConclusion S F k₀ K₀ α s ((b : ℝ) / ((b : ℝ) + 1)) ((b : ℝ)/2) := by
  obtain ⟨σ, hσ, C, hC, est⟩ := spectral_uniform hk hK hs hs' hi hα hα'
  refine ⟨σ, hσ, C, hC, ?_⟩
  intro a ha z hz K κ δ hw hd hb hm
  have hκ : κ ≤ K := by
    rcases hw.2 with e | ⟨_, he⟩
    · exact e.le.trans (hK.le.trans hw.1)
    · have hpos := (hk.trans hK).trans_le hw.1
      exact he.trans (mul_le_of_le_one_left hpos.le hα'.le)
  exact est a ha z hz K κ δ hw hd ((Helmholtz.Data.max_le_iff (show (Icc κ K).Nonempty from ⟨κ, le_rfl, hκ⟩) hb).mp hm)

/-- Pick a numerical fraction before taking the constants. The full
window estimate no longer has an aperture parameter in its hypotheses. -/
theorem full_window (hk : 0 < k₀) (hK : k₀ < K₀)
    (hs : (b : ℝ)/2 ≤ s) (hs' : s ≤ 5/2) (hi : UniformInputs S F b s k₀ K₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ S, ∀ z ∈ S, ∀ K δ : ℝ, K₀ ≤ K → 0 < δ →
      BddAbove (mismatch F a z '' Icc k₀ K) → maximum (mismatch F a z) (Icc k₀ K) ≤ δ →
      energyError a z ≤ C * (δ + radius K δ ^ (-s)) ∧
      uniformError a z ≤ C * (δ ^ ((b : ℝ) / ((b : ℝ) + 1)) + radius K δ ^ (-((b : ℝ)/2))) := by
  obtain ⟨σ, _, C, hC, est⟩ := spectral_windows hk hK hs hs' hi
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro a ha z hz K δ ht hd hb he
  simpa only [penalty_fixed] using est a ha z hz K k₀ δ ⟨ht, Or.inl rfl⟩ hd hb he

theorem windows_c11 (hk : 0 < k₀) (hK : k₀ < K₀)
    (hi : UniformInputs S F 4 2 k₀ K₀) (hα : 0 < α) (hα' : α < 1) :
    WindowConclusion S F k₀ K₀ α 2 (4/5) 2 := by
  simpa only [Nat.cast_ofNat, show (4:ℝ) + 1 = 5 by norm_num,
    show (4:ℝ)/2 = 2 by norm_num] using
    spectral_windows hk hK (b := 4) (s := 2) (by norm_num) (by norm_num) hi hα hα'

theorem windows_h52 (hk : 0 < k₀) (hK : k₀ < K₀)
    (hi : UniformInputs S F 3 (5/2) k₀ K₀) (hα : 0 < α) (hα' : α < 1) :
    WindowConclusion S F k₀ K₀ α (5/2) (3/4) (3/2) := by
  simpa only [Nat.cast_ofNat, show (3:ℝ) + 1 = 4 by norm_num] using
    spectral_windows hk hK (b := 3) (s := 5/2) (by norm_num) (by norm_num) hi hα hα'

#print axioms spectral_uniform
#print axioms spectral_windows
#print axioms full_window
#print axioms windows_c11
#print axioms windows_h52

end Helmholtz.Main
end
