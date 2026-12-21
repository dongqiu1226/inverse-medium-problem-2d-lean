import FinishABlocks
import FinishAContinuation

/-! Convert the pointwise formulation into the suprema of
main.tex 163–222 and include the near-field form of line 353.
No boundedness assumption on the prescribed map is needed. -/
noncomputable section
open Set Filter MeasureTheory
open Helmholtz.Data Helmholtz.HourD
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Nontrapping Helmholtz2D.Radius
namespace Helmholtz.Main

variable {H : Radial.Profile} {S : Set Medium} {F : Forward}
    {s r q k K K₀ κ α δ : ℝ} {m n : Medium}

def FiniteData (S : Set Medium) (F : Forward) :=
  ∀ k, 0 < k → ∀ m ∈ S, ∀ n ∈ S, BddAbove (mismatch F m n '' Ici k)

theorem FiniteData.band (hb : FiniteData S F) (hk : 0 < k) (hm : m ∈ S) (hn : n ∈ S)
    (hκ : k ≤ κ) (hd : maximum (mismatch F m n) (Icc κ K) ≤ δ) :
    onSet F (Icc κ K) δ m n := by
  have hi : Icc κ K ⊆ Ici k := fun _ hu => hκ.trans hu.1
  have ht := (hb k hk m hm n hn).mono (image_mono hi)
  exact fun x hx => (le_csSup ht (mem_image_of_mem _ hx)).trans hd

structure PaperRates (S : Set Medium) (F : Forward) (s r q : ℝ) : Prop where
  geometry : Geometry S
  estimates : StabilityRates S F s r q
  finite : FiniteData S F
  blocks : Nonempty (RadialBlocks S F)
  nearExists : ∃ e, NearData S F e
  near : ∀ k K₀ α : ℝ, 0 < k → k < K₀ → 0 < α → α < 1 →
    ∃ σ > (0:ℝ), ∀ e, NearData S F e → WFA0.Measured S e k K₀ α σ s r q

theorem PaperRates.fixed (h : PaperRates S F s r q) (hk : 0 < k) (hK : k < K₀) :
    ∃ C > (0:ℝ), ∀ m ∈ S, ∀ n ∈ S, ∀ K δ : ℝ, K₀ ≤ K → 0 < δ →
      maximum (mismatch F m n) (Icc k K) ≤ δ →
      energyError m n ≤ C * (δ + radius K δ ^ (-s)) ∧
      uniformError m n ≤ C * (δ ^ r + radius K δ ^ (-q)) := by
  obtain ⟨C,hC,est⟩ := h.estimates.fixed k K₀ hk hK
  exact ⟨C,hC,fun m hm n hn K δ ht hd hu =>
    est m hm n hn K δ ht hd (h.finite.band hk hm hn le_rfl hu)⟩

theorem PaperRates.moving (h : PaperRates S F s r q) (hk : 0 < k) (hK : k < K₀)
    (hα : 0 < α) (hu : α < 1) :
    ∃ σ > (0:ℝ), ∃ C > (0:ℝ), ∀ m ∈ S, ∀ n ∈ S, ∀ K κ δ : ℝ,
      K₀ ≤ K → k ≤ κ → κ ≤ α*K → 0 < δ → maximum (mismatch F m n) (Icc κ K) ≤ δ →
      energyError m n ≤ C * (penalty σ κ k δ + radius K δ ^ (-s)) ∧
      uniformError m n ≤ C * (penalty σ κ k δ ^ r + radius K δ ^ (-q)) := by
  obtain ⟨σ,hσ,C,hC,est⟩ := h.estimates.moving k K₀ α hk hK hα hu
  exact ⟨σ,hσ,C,hC,fun m hm n hn K κ δ ht hl hr hd he =>
    est m hm n hn K κ δ ⟨ht,Or.inr ⟨hl,hr⟩⟩ hd (h.finite.band hk hm hn hl he)⟩

theorem PaperRates.full (h : PaperRates S F s r q) (hk : 0 < k) :
    (∃ C > (0:ℝ), ∀ m ∈ S, ∀ n ∈ S,
      energyError m n ≤ C * maximum (mismatch F m n) (Ici k)) ∧
    (∃ C > (0:ℝ), ∀ m ∈ S, ∀ n ∈ S,
      uniformError m n ≤ C * maximum (mismatch F m n) (Ici k) ^ r) := by
  obtain ⟨⟨C,hC,energy⟩,⟨D,hD,uniform⟩⟩ := h.estimates.full k hk
  exact ⟨⟨C,hC,fun m hm n hn => energy m hm n hn (h.finite k hk m hm n hn)⟩,
    ⟨D,hD,fun m hm n hn => uniform m hm n hn (h.finite k hk m hm n hn)⟩⟩

theorem paper_rates (c : ClassicalFacts H) (hf : ForwardProblem S F)
    (geo : Geometry S) (hs : 0 ≤ s) (hq : 0 ≤ q)
    (hb : FiniteData S F) (Z : RadialBlocks S F) (h : StabilityRates S F s r q) : PaperRates S F s r q := by
  have hd : ∀ n ∈ S, ContDiff ℝ 1 n.n := by
    obtain ⟨_,_,_,_,_,hS,_⟩ := geo
    exact fun n hn => (hS n hn).1
  refine ⟨geo,h,hb,⟨Z⟩,near_data c hf hd,?_⟩
  intro k K₀ α hk hK hα hu
  obtain ⟨σ,hσ,est⟩ := h.moving k K₀ α hk hK hα hu
  refine ⟨σ,hσ,?_⟩
  intro e he
  obtain ⟨A,hA,hc⟩ := he.compare c hk
  exact near_measurement (hk.trans hK) hA hc hs hq est

open Nontrapping.LongChain Nontrapping.ShellGain.Annulus in
theorem PaperRates.proposition_4_1 (H : PaperRates S F s r q)
    {φ : Data.Plane → ℂ} (hp : Continuous φ) (hk : HasCompactSupport φ)
    (ha : Annular φ) :
    ∃ (T : ℝ → Op) (a b C d L : ℝ), SymbolOf T φ ∧ 0 < a ∧ a < b ∧ 0 < C ∧
      0 < d ∧ 0 < L ∧ ∀ m ∈ S, ∀ n ∈ S, ∀ h, 0 < h → h < d →
        ‖T h (contrast m n)‖ ≤ C * Real.sqrt h * window (mismatch F m n) a b h +
          C * Real.sqrt h * (quarterClosed (mediumProfile m n) (L/h) +
            negativeNorm (mediumProfile m n)) := by
  obtain ⟨Z⟩ := H.blocks
  exact general Z hp hk ha

#print axioms PaperRates.proposition_4_1
#print axioms PaperRates.fixed
#print axioms PaperRates.moving
#print axioms PaperRates.full
end Helmholtz.Main
end
