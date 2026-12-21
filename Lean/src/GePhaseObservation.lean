import GeSignalScale

/-!
Lemma 5.4, lines 1585–1617. Classification C.
Join the actual measured field to the sine decomposition. The
constant depends only on the transfer, geometry and regularity
bounds. Neither the frequency nor either field enters it.
-/

noncomputable section
namespace Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real

open Helmholtz.Simple.ContinuousBand

def phaseBandCost (n : ℕ) (β L H W c B C F G X₀ : ℝ) :=
  splitCost (order n β)
    (phaseUniform n β L H W (observationCost L c B C F G X₀)) L

theorem from_fields {n : ℕ} {β L H W M c B C F G X₀ : ℝ}
    (hL : 0 < L) (hβ : 0 < β) (hH : 0 ≤ H) (hW : 0 ≤ W)
    (hm : 5 ≤ order n β) (hc : 0 < c) (hF : 0 ≤ F) (hG : 0 ≤ G)
    {u v a b r q : Phase} {R S U V : Signal} {E : Set Pair} {η k X : ℝ}
    (hk : 0 < k) (hη : 0 ≤ η) (hX : 0 ≤ X) (hh : X ≤ X₀)
    (hw : Regular (u-v) M) (ht : HolderTop (u-v) (n+1) β H)
    (hp : periodic2 (u-v) L) (hB : ∀ x y, |(u-v) x y| ≤ W)
    (hd : ∀ s, u s s = v s s)
    (he : MeasurableSet E) (hz : ∀ z ∉ E, u z.1 z.2 = v z.1 z.2)
    (h₁ : expansionOn E k c B u a r U R)
    (h₂ : expansionOn E k c B v b q V S)
    (hV : Integrable (sigSq (U-V)) (endpoints L))
    (hR : remBound L k C E R) (hS : remBound L k C E S)
    (hv : measureCost L U V ≤ (F*η+G/k*X)^2) :
    let D := η+k⁻¹
    let Z := phaseBandCost n β L H W c B C F G X₀
    0 < Z ∧ twoNorm L (u-v) ≤ Z*(D/k + D^(order n β+1)) ∧
      SplitAt L k D (order n β) Z (u-v) := by
  have hw' := regular_first hw
  have hg := field_integral hL.le hk hc he hw'.1 h₁ h₂ hz hV hR hS
  have hg' := signal_scale hk hη hc hF hG hX hh hv hg
  have hzero : ∀ s, (u-v) s s = 0 := by
    intro s
    simp [hd s]
  exact holder_split hL hβ hH hW hm hw ht hp hB hzero
    (observationCost_nonneg _ _ _ _ _ _ hc)
    (add_pos_of_nonneg_of_pos hη (inv_pos.mpr hk)) hk hg'

#print axioms from_fields
end Helmholtz.Simple.PhaseLift.Single
end
