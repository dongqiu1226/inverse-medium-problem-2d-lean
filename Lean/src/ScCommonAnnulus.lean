import ScRetainedBox

/-!
Lemma 4.8, lines 1225–1244. One choice of γ and φ
for all small boxes near the whole compact output set.
Both the miss alternative and the case with no meetings
are covered.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Concentration hiding Plane
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Nontrapping.EscapeGraph


def narrow (a : Phase → ℝ) (r B δ : ℝ) : Prop :=
  ∀ u ∈ tsupport a, ‖u.2‖ ∈ Icc r B ∧ centers (tsupport a) u.2 δ

def overlap (a b : Phase → ℝ) (d ρ : ℝ) : Prop :=
  ∀ u ∈ tsupport a, ∀ v ∈ tsupport b, dist u.1 v.1 < d ∧ ‖v.1‖ ≤ ρ

def spatialJoin (a : Phase → ℝ) (f : Fn) (γ : ℝ) (x : Plane) : Prop :=
  ∀ u ∈ tsupport a, |f u.1 - f x| ≤ γ/2

variable {m f : Fn} {Z : Set Phase} {C ρ E c τ r B : ℝ}

/-- The constants precede all choices of the output, both
input boxes, the Fourier cutoffs, the two rows and h. -/
theorem simultaneous_annulus (hf : CompleteFlow m) (hd : ContDiff ℝ 1 m)
    (hb : Bounds m C) (hflat : flatOutside m ρ) (hk : IsCompact Z)
    (he : ∀ z ∈ Z, E ≤ sampledEnergy m z) (hp : 0 < E) (hc : 0 < c)
    (hv : ∀ x : Plane, ‖x‖ ≤ ρ → Positive m f c x) (hcf : Continuous f)
    (hτ : 0 < τ) (T : ℝ) (hr : 0 < r) (hu : r ≤ B) :
    let γ := orderGap c C E τ
    0 < γ ∧ ∃ (d : ℝ) (φ : Plane → ℝ), 0 < d ∧ 0 < boxMargin r B d ∧
      SumAnnulus (d/2) (4*B+d) φ ∧
      ∀ z ∈ Z, ∀ t : ℝ, τ ≤ |t| → |t| ≤ T →
      ∀ A F : Set Phase, A ⊆ Metric.closedBall z d → F ⊆ Metric.closedBall z d →
      ∀ a b : Phase → ℝ, narrow a r B (boxMargin r B d) →
      narrow b r B (boxMargin r B d) → overlap a b d ρ →
      ¬FlowNear m d (-t) A (tsupport a) ∨ ¬FlowNear m d t F (tsupport b) ∨
      (commonAngle (r/2) (2*B) (d/B^2/2) a b ∧
       (∀ x y : Plane, |f x - f z.1| ≤ γ/2 → spatialJoin a f γ y → f x+2*γ ≤ f y) ∧
       ∀ β κ : Plane → ℝ, targets (tsupport a) β (boxMargin r B d) →
         targets (tsupport b) κ (boxMargin r B d) →
         ∀ u v h, sumSupported h (d/2) (4*B+d) (inserted h β u) (inserted h κ v)) := by
  obtain ⟨hg,d,hp',h⟩ :=
    long_miss_or_order hf hd hb hflat hk he hp hc hv hcf hτ T
  obtain ⟨φ,hφ⟩ := annulus_exists (half_pos hp') (show d/2 ≤ 4*B+d by linarith)
  refine ⟨hg,d,φ,hp',margin_positive hr (hr.trans_le hu) hp',hφ,?_⟩
  intro z hz t ht ht' A F hA hF a b ha hb' hov
  by_cases hl : FlowNear m d (-t) A (tsupport a)
  · by_cases hr' : FlowNear m d t F (tsupport b)
    · obtain ⟨l,hl',p,hp'',h₁⟩ := h z hz t ht ht' A F _ _ hA hF hl hr'
      obtain ⟨h₂,h₃⟩ := hov l hl' p hp''
      obtain ⟨h₄,_,h₅,h₆⟩ := h₁ h₂ h₃
      obtain ⟨h₇,h₈⟩ := ha l hl'
      obtain ⟨h₉,h₁₀⟩ := hb' p hp''
      refine Or.inr (Or.inr ⟨retained_angle hr hp' h₇ h₉ h₆ h₈ h₁₀,?_,?_⟩)
      · intro x y hx hy
        linarith only [(abs_le.mp hx).2,(abs_le.mp (hy l hl')).2,h₄]
      intro β κ hβ hκ
      exact retained_sum hp' h₇.2 h₉.2 h₅ (hβ l hl') (hκ p hp'')
    exact Or.inr (Or.inl hr')
  exact Or.inl hl

#print axioms simultaneous_annulus

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
