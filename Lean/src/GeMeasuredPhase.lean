import GeOriginalPhase

/-!
Lemma 5.4, lines 1475–1477 and 1585–1618. Classification C.
The phases are the optical travels of the two minimizing families.
Use the same boundary map to form E₀ and the support of both WKB
remainders. The diagonal is excluded by the geometric threshold.
-/

noncomputable section
namespace Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real

open Helmholtz.Simple.ContinuousBand
open Helmholtz.Simple.OpticalEstimate
open Helmholtz.Simple.OpticalComparison

def away (σ : ℝ → Plane) (ρ : ℝ) := {z : Pair | ρ ≤ dist (σ z.1) (σ z.2)}

def freeShort (σ : ℝ → Plane) (ρ : ℝ) (u : Phase) :=
  ∀ x y : ℝ, dist (σ x) (σ y) < 2*ρ → u x y = dist (σ x) (σ y)

theorem away_measurable {σ : ℝ → Plane} (hσ : Continuous σ) (ρ : ℝ) :
    MeasurableSet (away σ ρ) :=
  (isClosed_le continuous_const
    ((hσ.comp continuous_fst).dist (hσ.comp continuous_snd))).measurableSet

theorem short_same {σ : ℝ → Plane} {ρ : ℝ} {u t : Phase}
    (hρ : 0 < ρ) (hu : freeShort σ ρ u) (ht : freeShort σ ρ t) :
    ∀ z ∉ away σ ρ, u z.1 z.2 = t z.1 z.2 := by
  intro z hz
  have h₀ : dist (σ z.1) (σ z.2) < ρ := lt_of_not_ge hz
  have he : dist (σ z.1) (σ z.2) < 2*ρ := by linarith
  exact (hu _ _ he).trans (ht _ _ he).symm

theorem measured_phaseband {n : ℕ} {β b H W M c B C F G P ρ : ℝ}
    (hb : 1 < b) (hβ : 0 < β) (hH : 0 ≤ H) (hW : 0 ≤ W) (hM : 0 ≤ M)
    (hm : 5 ≤ order n β) (hc : 0 < c) (hF : 0 ≤ F) (hG : 0 ≤ G)
    {d a : Medium} {v : Physical} (hu : UpperPair b P d a) (hv : IsDifference v d a)
    {ι γ : OpticalComparison.Rays} {j j' : OpticalComparison.Boundary}
    (hd : Minimizing b d ι) (ha : Minimizing b a γ)
    (hi : OpticalComparison.Joint ι) (hγ : OpticalComparison.Joint γ)
    (hj : Incoming b (travel d ι) j) (hj' : Incoming b (travel a γ) j')
    (hs : Santalo b d ι j) (hs' : Santalo b a γ j')
    (hz : FlatDiagonal b (OpticalComparison.gap d a ι γ))
    {A A' r q : Phase} {R S U V : Signal} {σ : ℝ → Plane} {η k : ℝ}
    (hk : 0 < k) (hη : 0 ≤ η)
    (hw : Regular (OpticalComparison.gap d a ι γ) M)
    (ht : HolderTop (OpticalComparison.gap d a ι γ) (n+1) β H)
    (hp : periodic2 (OpticalComparison.gap d a ι γ) (period b))
    (hB : ∀ x y, |OpticalComparison.gap d a ι γ x y| ≤ W)
    (hσ : Continuous σ) (hρ : 0 < ρ)
    (hshort : freeShort σ ρ (travel d ι)) (hshort' : freeShort σ ρ (travel a γ))
    (h₁ : expansionOn (away σ ρ) k c B (travel d ι) A r U R)
    (h₂ : expansionOn (away σ ρ) k c B (travel a γ) A' q V S)
    (hV : Integrable (sigSq (U-V)) (endpoints (period b)))
    (hR : remBound (period b) k C (away σ ρ) R)
    (hS : remBound (period b) k C (away σ ρ) S)
    (htransfer : measureCost (period b) U V ≤ (F*η+G/k*‖v‖)^2) :
    let m := order n β
    let D := η+k⁻¹
    let Z := wholeCost n β b H W M c B C F G P
    let w := OpticalComparison.gap d a ι γ
    let Y := twoNorm (period b) w
    0 < Z ∧ Y ≤ Z*(D/k + D^(m+1)) ∧ ‖v‖ ≤ Z*Y^((4:ℝ)/5) ∧
      SplitAt (period b) k D m Z w := by
  have hgap := short_same hρ hshort hshort'
  have h₀ (s : ℝ) : travel d ι s s = travel a γ s s :=
    hgap (s,s) (by simp [away,hρ.not_ge])
  exact phaseband (u := travel d ι) (t := travel a γ)
    hb hβ hH hW hM hm hc hF hG hu hv hk hη hw ht hp hB h₀
    (away_measurable hσ ρ) hgap h₁ h₂ hV hR hS htransfer
    (optical_bound hb hd ha hi hγ hj hj' hs hs' hz hw)

#print axioms away_measurable
#print axioms short_same
#print axioms measured_phaseband
end Helmholtz.Simple.PhaseLift.Single
end
