import GePhaseObservation

/-!
Lemma 5.4, lines 1585–1618. Classification C.
Both preliminary estimates and the decomposition, with one constant,
in terms of the exact conclusions of the preceding measurement,
optical and rigidity steps. The Hölder integer ℓ is indexed by n+1,
as ℓ+β ≥ 5 and 0 < β ≤ 1 exclude ℓ = 0.
-/

noncomputable section
namespace Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real

open Helmholtz.Simple.ContinuousBand
open Helmholtz.Simple.OpticalEstimate
open Helmholtz.Simple.OpticalComparison

theorem SplitAt.grow {w : Phase} {D L m k C F : ℝ} (h : SplitAt L k D m C w)
    (hk : 0 < k) (hD : 0 < D) (hf : C ≤ F) : SplitAt L k D m F w := by
  obtain ⟨u,v,hw,hu,hv,hs,h₀,h₁,h₂⟩ := h
  exact ⟨u,v,hw,hu,hv,hs,
    h₀.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hf hD.le) hk.le),
    h₁.trans (mul_le_mul_of_nonneg_right hf (by positivity)),
    h₂.trans (mul_le_mul_of_nonneg_right hf (by positivity))⟩

def wholeCost (n : ℕ) (β b H W M c B C F G P : ℝ) :=
  max (physicalCost P (period b) M)
    (phaseBandCost n β (period b) H W c B C F G (Real.sqrt (prior b P)))

theorem contrast_prior {d a : Medium} {b P : ℝ} {v : Physical}
    (hb : 1 < b) (hu : UpperPair b P d a) (hv : IsDifference v d a) :
    ‖v‖ ≤ Real.sqrt (prior b P) :=
  Real.le_sqrt_of_sq_le ((le_mul_of_one_le_left (sq_nonneg _)
    (by linarith [Real.pi_gt_three] : (1:ℝ) ≤ 2*π)).trans (energy_prior hv hb hu))

theorem phaseband {n : ℕ} {β b H W M c B C F G P : ℝ}
    (hb : 1 < b) (hβ : 0 < β) (hH : 0 ≤ H) (hW : 0 ≤ W) (hM : 0 ≤ M)
    (hm : 5 ≤ order n β) (hc : 0 < c) (hF : 0 ≤ F) (hG : 0 ≤ G)
    {d a : Medium} {v : Physical} (hu : UpperPair b P d a) (hv : IsDifference v d a)
    {u t A A' r q : Phase} {R S U V : Signal} {E : Set Pair} {η k : ℝ}
    (hk : 0 < k) (hη : 0 ≤ η)
    (hw : Regular (u-t) M) (ht : HolderTop (u-t) (n+1) β H)
    (hp : periodic2 (u-t) (period b)) (hB : ∀ x y, |(u-t) x y| ≤ W)
    (hd : ∀ s, u s s = t s s)
    (he : MeasurableSet E) (hz : ∀ z ∉ E, u z.1 z.2 = t z.1 z.2)
    (h₁ : expansionOn E k c B u A r U R)
    (h₂ : expansionOn E k c B t A' q V S)
    (hV : Integrable (sigSq (U-V)) (endpoints (period b)))
    (hR : remBound (period b) k C E R) (hS : remBound (period b) k C E S)
    (htransfer : measureCost (period b) U V ≤ (F*η+G/k*‖v‖)^2)
    (hrigid : 2*π*‖opticalL2 d b - opticalL2 a b‖^2 ≤
      energy (period b) (PhaseLift.tangent (u-t))) :
    let m := order n β
    let D := η+k⁻¹
    let Z := wholeCost n β b H W M c B C F G P
    let Y := twoNorm (period b) (u-t)
    0 < Z ∧ Y ≤ Z*(D/k + D^(m+1)) ∧ ‖v‖ ≤ Z*Y^((4:ℝ)/5) ∧
      SplitAt (period b) k D m Z (u-t) := by
  have hb₀ : 0 < b := by linarith
  have hL : 0 < period b := by unfold period; positivity
  have hD := add_pos_of_nonneg_of_pos hη (inv_pos.mpr hk)
  obtain ⟨ha,h₃,h₄⟩ := from_fields hL hβ hH hW hm hc hF hG hk hη (norm_nonneg _)
    (contrast_prior hb hu hv) hw ht hp hB hd he hz h₁ h₂ hV hR hS htransfer
  have h₅ := physical_four_fifths hb hu hv hL hM hw hp.1 hrigid
  exact ⟨ha.trans_le (le_max_right _ _),
    h₃.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),
    h₅.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (two_nonneg _ _) _)),
    h₄.grow hk hD (le_max_right _ _)⟩

#print axioms SplitAt.grow
#print axioms contrast_prior
#print axioms phaseband
end Helmholtz.Simple.PhaseLift.Single
end
