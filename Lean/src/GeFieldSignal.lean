import GeWkbGap

/-!
Lemma 5.4, lines 1599–1601. Classification C.
Use the product of arc-length measures. The diagonal neighborhood
where the Green expansion is not available is removed by an indicator
of the same measurable set on both fields.
-/

noncomputable section
namespace Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real

open Helmholtz.Simple.ContinuousBand

def sigSq (R : Signal) (z : Pair) := ‖R z.1 z.2‖^2
def phaseSq (k : ℝ) (w : Phase) (z : Pair) := gap (k*w z.1 z.2)^2
def measureCost (L : ℝ) (U V : Signal) :=
  ∫ z, sigSq (U-V) z ∂endpoints L

def expansionOn (E : Set Pair) (k c B : ℝ)
    (τ a b : Phase) (U R : Signal) : Prop :=
  ∀ z ∈ E, c ≤ a z.1 z.2 ∧ |b z.1 z.2| ≤ B ∧
    U z.1 z.2 = wkb k (τ z.1 z.2) (a z.1 z.2) (b z.1 z.2) + R z.1 z.2

def remBound (L k C : ℝ) (E : Set Pair) (R : Signal) : Prop :=
  IntegrableOn (sigSq R) E (endpoints L) ∧
    (∫ z in E, sigSq R z ∂endpoints L) ≤ (C/k)^2

variable {L k c B C : ℝ} {E : Set Pair}
  {u v a b r q : Phase} {R S U V : Signal}

theorem field_point (hk : 0 < k) (hc : 0 < c)
    (h₁ : expansionOn E k c B u a r U R)
    (h₂ : expansionOn E k c B v b q V S)
    (hz : ∀ z ∉ E, u z.1 z.2 = v z.1 z.2) (z : Pair) :
    c^2 * phaseSq k (u-v) z ≤
      4*(sigSq (U-V) z + (2*B/k)^2 + E.indicator (sigSq R) z + E.indicator (sigSq S) z) := by
  by_cases he : z ∈ E
  · rw [indicator_of_mem he,indicator_of_mem he]
    obtain ⟨ha,hr,hU⟩ := h₁ z he
    obtain ⟨hb,hq,hV⟩ := h₂ z he
    exact wkb_compare hk hc ha hb hr hq hU hV
  · have h : gap (k*(u z.1 z.2 - v z.1 z.2)) = 0 := by
      simp [hz z he,gap,wave]
    simp only [phaseSq,Pi.sub_apply,h,indicator_of_notMem he,sigSq,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]
    positivity

theorem area_const (hL : 0 ≤ L) (d : ℝ) :
    Integrable (fun _ : Pair ↦ d) (endpoints L) ∧
      (∫ _z : Pair, d ∂endpoints L) = L^2*d := by
  have h := box_eq (G := fun _ _ ↦ d) continuous_const hL
  exact ⟨h.1,h.2.trans (box_const _ _)⟩

theorem field_integral (hL : 0 ≤ L) (hk : 0 < k) (hc : 0 < c)
    (he : MeasurableSet E) (hw : Joint (u-v))
    (h₁ : expansionOn E k c B u a r U R)
    (h₂ : expansionOn E k c B v b q V S)
    (hz : ∀ z ∉ E, u z.1 z.2 = v z.1 z.2)
    (hV : Integrable (sigSq (U-V)) (endpoints L))
    (hR : remBound L k C E R) (hS : remBound L k C E S) :
    c^2*gapMass L k (u-v) ≤
      4*(measureCost L U V + L^2*(2*B/k)^2 + (C/k)^2 + (C/k)^2) := by
  obtain ⟨ha,ha'⟩ := area_const hL ((2*B/k)^2)
  have hr := hR.1.integrable_indicator he
  have hs := hS.1.integrable_indicator he
  obtain ⟨hg,hg'⟩ := box_eq (gap_joint k hw) hL
  have hl : Integrable (phaseSq k (u-v)) (endpoints L) := hg
  have h := integral_mono (hl.const_mul (c^2))
    ((((hV.add ha).add hr).add hs).const_mul 4) (field_point hk hc h₁ h₂ hz)
  simp only [integral_const_mul] at h
  rw [integral_add' ((hV.add ha).add hr) hs,integral_add' (hV.add ha) hr,
    integral_add' hV ha,integral_indicator he,integral_indicator he,ha'] at h
  have h₀ : (∫ z, phaseSq k (u-v) z ∂endpoints L) = gapMass L k (u-v) := hg'
  rw [h₀] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl hR.2) hS.2) (by norm_num))

#print axioms field_point
#print axioms area_const
#print axioms field_integral
end Helmholtz.Simple.PhaseLift.Single
end
