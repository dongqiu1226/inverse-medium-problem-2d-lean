import HourLongBand
import HourDBand

/- General C^{l,β} classes in the full unit disk. The smaller support
   constraint on sharpness examples is not needed for the upper estimates. -/
noncomputable section
namespace Helmholtz.Simple.Diff
open Helmholtz.Data Helmholtz.P1S5Flow Helmholtz.HourD

theorem regular_input {S : Set Medium} {l : ℕ} {β ε m : ℝ} {F : Forward} {p : Parameters m}
    (hS : S ⊆ regular l β ε) (h : AnalyticBounds S F m p) :
    ∃ q : Parameters m, p.A ≤ q.A ∧ q.K₀ = p.K₀ ∧ q.t₀ = p.t₀ ∧
      PaperInput S F m q := by
  have hk : 0 < p.K₀ := by linarith [p.hK₀]
  have ht := p.ht₀
  let r := min (p.t₀ ^ (m + 1 / 2)) (p.K₀ ^ (-m))
  let s := min (p.t₀ ^ m) (p.K₀ ^ (-m))
  have hr : 0 < r := by unfold r; positivity
  have hs : 0 < s := by unfold s; positivity
  let A := max p.A (max (supportCost * (2*ε) / r) (2*ε / s))
  have hA : p.A ≤ A := le_max_left _ _
  let q : Parameters m := { p with A := A, hA := p.hA.trans_le hA, dominates := p.dominates.trans hA }
  refine ⟨q,hA,rfl,rfl,?_,?_,?_,h.geometric,?_⟩
  · intro a ha b hb
    exact (regular_energy_bound (hS ha) (hS hb)).trans ((div_le_iff₀ hr).mp
      ((le_max_left _ _).trans (le_max_right _ _)))
  · intro a ha b hb
    exact (regular_uniform_bound (hS ha) (hS hb)).trans ((div_le_iff₀ hs).mp
      ((le_max_right _ _).trans (le_max_right _ _)))
  · intro a ha b hb K hK
    exact ((h.continuous a ha).sub (h.continuous b hb)).norm.mono
      (fun k hk => show 1 ≤ k from by linarith [show K/2 ≤ k from hk.1])
  · intro a ha b hb K δ hK hδ hmean
    dsimp only
    intro hQ
    obtain ⟨x,z,hx,hz,hex,h₂,hu⟩ := h.continued a ha b hb K δ hK hδ hmean hQ
    have hpos : 0 < effectiveRadius K δ :=
      lt_of_lt_of_le (mul_pos (zero_lt_one.trans_le p.hD) (by linarith)) hQ
    have htail := mul_le_mul_of_nonneg_right hA
      (Real.rpow_pos_of_pos hpos (-m)).le
    exact ⟨x,z,hx,hz,hex.trans (mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le),
      h₂.trans (add_le_add le_rfl htail),hu.trans (add_le_add le_rfl htail)⟩

variable {S : Set Medium} {l : ℕ} {β ε m : ℝ} {F : Forward}
  {p : Parameters m} {H : Helmholtz.Radial.Profile}

theorem physical_analytic
    (hm : m = (l:ℝ)+β) (hb : 0 < β) (hb' : β ≤ 1) (he : 0 ≤ ε)
    (hS : S ⊆ regular l β ε) (hg : Geometric S F m p)
    (c : ClassicalFacts H) (g : Geometry S) (f : Acoustic.ForwardProblem S F) :
    ∃ q : Parameters m, p.A ≤ q.A ∧ p.K₀ = q.K₀ ∧ p.t₀ = q.t₀ ∧
      AnalyticBounds S F m q := by
  refine analytic hm hb hb' he hS ?_ hg (mean_windows c g f)
  obtain ⟨a,B,Z,_,_,hreg,_⟩ := g
  intro u hu
  exact (forward_continuous c f hu (hreg u hu).1).mono
    (fun _ hk => show (0:ℝ) < _ from zero_lt_one.trans_le hk)

def UpperRates (S : Set Medium) (F : Forward) (m : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ K : ℝ, 2 ≤ K → ∀ u ∈ S, ∀ v ∈ S,
    (∀ k ∈ Data.band K,
      energyError u v ≤ C * psi2 m K (mismatch F u v k) K ∧
      uniformError u v ≤ C * psiInf m K (mismatch F u v k) K) ∧
    (∀ δ : ℝ, 0 < δ → onMean F K δ u v →
      energyError u v ≤ C * psi2 m K δ (effectiveRadius K δ) ∧
      uniformError u v ≤ C * psiInf m K δ (effectiveRadius K δ))

theorem upper_from_geometric
    (hm : m = (l:ℝ)+β) (hb : 0 < β) (hb' : β ≤ 1) (he : 0 ≤ ε)
    (hS : S ⊆ regular l β ε) (hg : Geometric S F m p)
    (c : ClassicalFacts H) (g : Geometry S) (f : Acoustic.ForwardProblem S F) :
    UpperRates S F m := by
  obtain ⟨q,_,_,_,hq⟩ := physical_analytic hm hb hb' he hS hg c g f
  obtain ⟨r,_,_,_,hr⟩ := regular_input hS hq
  let C := max r.A r.bandCost
  have ha : r.A ≤ C := le_max_left _ _
  have hd : r.bandCost ≤ C := le_max_right _ _
  refine ⟨C,r.hA.trans_le ha,?_⟩
  intro K hK u hu v hv
  have hk : 0 < K := by linarith
  constructor
  · intro k h
    have ht := mismatch_nonneg F u v k
    obtain ⟨h₂,hSup⟩ := paper_single hr hK hu hv h le_rfl
    exact ⟨h₂.trans (mul_le_mul_of_nonneg_right ha (by unfold psi2; positivity)),
      hSup.trans (mul_le_mul_of_nonneg_right ha (by unfold psiInf; positivity))⟩
  · intro δ hδ hmean
    have hq' : 0 < effectiveRadius K δ := hk.trans_le (Helmholtz2D.Radius.radius_ge hk hδ)
    obtain ⟨h₂,hSup⟩ := paper_band hr hK hδ hu hv hmean
    exact ⟨h₂.trans (mul_le_mul_of_nonneg_right hd (by unfold psi2; positivity)),
      hSup.trans (mul_le_mul_of_nonneg_right hd (by unfold psiInf; positivity))⟩

end Helmholtz.Simple.Diff
end
