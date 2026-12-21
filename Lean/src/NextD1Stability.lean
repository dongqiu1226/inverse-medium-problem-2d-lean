import NextA2Optics
import NextD1Kernel
import NextD1Experiment
import NextA3WindowC11
import Helmholtz.MainStability

/-! main.tex 193–222. The same estimate is evaluated first on a
subinterval and then on the fixed lower endpoint. In particular this
step does not require an a priori boundedness assertion for the data. -/
noncomputable section
open Set MeasureTheory Filter
open Helmholtz.Data Helmholtz.Nontrapping Helmholtz2D.Radius
namespace Helmholtz.Main
open Helmholtz.HourD Helmholtz.Nontrapping.ShellGain
open Helmholtz.Nontrapping.PhysicalPrior (C11 Sobolev)
open Helmholtz.Acoustic (ForwardProblem)

variable {S : Set Medium} {F : Forward} {s r q a b W k K₀ α : ℝ} {Y : Radial.Profile}

theorem pointwise_window (hk : 0 < k) (hK : k < K₀) (hu : α < 1)
    (h : WindowConclusion S F k K₀ α s r q) :
    ∃ σ : ℝ, 0 < σ ∧ stabilityStatement S F k K₀ α σ s r q := by
  obtain ⟨σ,hσ,C,hC,est⟩ := h
  refine ⟨σ,hσ,C,hC,?_⟩
  intro m hm n hn K κ δ hw hd he
  have hp : 0 < K := (hk.trans hK).trans_le hw.1
  have hl : κ ≤ K := by
    rcases hw.2 with h|h
    · exact h.trans_le (hK.le.trans hw.1)
    · exact h.2.trans (mul_le_of_le_one_left hp.le hu.le)
  have hup : δ ∈ upperBounds (mismatch F m n '' Icc κ K) := by
    rintro _ ⟨t,ht,rfl⟩
    exact he t ht
  exact est m hm n hn K κ δ hw hd ⟨δ,hup⟩
    (csSup_le ((nonempty_Icc.mpr hl).image _) hup)

/-- The frequency limits are simultaneous with the finite-window estimates.
The data exponent on the all-frequency uniform estimate is also retained. -/
structure StabilityRates (S : Set Medium) (F : Forward) (s r q : ℝ) : Prop where
  moving : ∀ k K₀ α : ℝ, 0 < k → k < K₀ → 0 < α → α < 1 →
    ∃ σ : ℝ, 0 < σ ∧ stabilityStatement S F k K₀ α σ s r q
  fixed : ∀ k K₀ : ℝ, 0 < k → k < K₀ →
    ∃ C : ℝ, 0 < C ∧ ∀ m ∈ S, ∀ n ∈ S, ∀ K δ : ℝ,
      K₀ ≤ K → 0 < δ → onSet F (Icc k K) δ m n →
      energyError m n ≤ C * (δ + radius K δ ^ (-s)) ∧
      uniformError m n ≤ C * (δ ^ r + radius K δ ^ (-q))
  unique : ∀ x y : ℝ, 0 ≤ x → x < y → ∀ m ∈ S, ∀ n ∈ S,
    (∀ t ∈ Ioo x y, F m t = F n t) → m.n = n.n
  full : ∀ k : ℝ, 0 < k →
    (∃ C : ℝ, 0 < C ∧ ∀ m ∈ S, ∀ n ∈ S, BddAbove (mismatch F m n '' Ici k) →
      energyError m n ≤ C * maximum (mismatch F m n) (Ici k)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ m ∈ S, ∀ n ∈ S, BddAbove (mismatch F m n '' Ici k) →
      uniformError m n ≤ C * maximum (mismatch F m n) (Ici k) ^ r)

theorem rates_of_windows (hs : 0 < s) (hr : 0 ≤ r) (hq : 0 < q)
    (windows : ∀ k K₀ α : ℝ, 0 < k → k < K₀ → 0 < α → α < 1 →
      WindowConclusion S F k K₀ α s r q) : StabilityRates S F s r q := by
  have moving := fun k K₀ α hk hK hα hu =>
    pointwise_window hk hK hu (windows k K₀ α hk hK hα hu)
  have fixed (k K₀ : ℝ) (hk : 0 < k) (hK : k < K₀) :
      ∃ σ : ℝ, stabilityStatement S F k K₀ (1/2) σ s r q := by
    obtain ⟨σ,_,h⟩ := moving k K₀ (1/2) hk hK (by norm_num) (by norm_num)
    exact ⟨σ,h⟩
  refine ⟨moving,?_,?_,?_⟩
  · intro k K₀ hk hK
    obtain ⟨_,h⟩ := fixed k K₀ hk hK
    exact fixed_lower_endpoint h
  · intro x y hx hy m hm n hn he
    exact open_interval_unique hs hx hy fixed hm hn he
  · intro k hk
    obtain ⟨_,h⟩ := fixed k (k+1) hk (by linarith)
    exact ⟨all_frequencies h hs,all_frequencies_uniform h hr hq⟩

theorem theorem_1_1 (o : CoreOptics) (c : ClassicalFacts Y) (hj : BesselNormalization Y)
    (ac : Arc.Analytical Y) (ha : 0 < a)
    (hb : ∀ m ∈ S, ∀ x, a ≤ m.n x ∧ m.n x ≤ b) (he : Escapes S)
    (hW : 0 ≤ W) (hf : ForwardProblem S F) :
    ((∀ m ∈ S, C11 W m) → StabilityRates S F 2 (4/5) 2) ∧
    ((∀ m ∈ S, Sobolev (5/2) W m) → StabilityRates S F (5/2) (3/4) (3/2)) := by
  constructor
  · intro hp
    obtain ⟨_,_,_,_,_,E⟩ := Arc.experiment_c11 o.expand c hj ac Arc.seed_kernel ha hb he
      (by norm_num : (5:ℝ) ≤ 8) zero_lt_one hW hp
    apply rates_of_windows (by norm_num) (by norm_num) (by norm_num)
    intro k K₀ α hk hK hα hu
    exact E.c11_window hk hK hα hu hW hp he o.expand hf
  · intro hp
    obtain ⟨_,_,_,_,_,E⟩ := Arc.experiment_sobolev o.expand c hj ac Arc.seed_kernel ha hb he
      (by norm_num : (5:ℝ) ≤ 8) zero_lt_one hW hp
    apply rates_of_windows (by norm_num) (by norm_num) (by norm_num)
    intro k K₀ α hk hK hα hu
    exact E.sobolev_window hk hK hα hu hW hp he o.expand hf

#print axioms theorem_1_1
end Helmholtz.Main
end
