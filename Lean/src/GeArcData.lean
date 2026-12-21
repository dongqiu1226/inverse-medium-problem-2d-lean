import GeMeasuredPhase

/-!
Section 5, lines 1430, 1444–1455, 1475–1493 and 1585–1618.
Classification C. Explicit boundary points with arc length s and
angle s/b. The observation is sqrt(k) times the Green function and
the far-field norm uses unnormalized arc-length measure on S¹×S¹.
-/

noncomputable section
namespace Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real

open Helmholtz.Simple.ContinuousBand
open Helmholtz.Simple.OpticalEstimate
open Helmholtz.Simple.OpticalComparison

abbrev GreenKernel := Medium → ℝ → Plane → Plane → ℂ
abbrev FarKernel := Medium → ℝ → Signal

def boundaryPoint (b s : ℝ) : Plane :=
  !₂[b*Real.cos (s/b), b*Real.sin (s/b)]

def nearObservation (G : GreenKernel) (d : Medium) (b k : ℝ) : Signal :=
  fun s t ↦ (Real.sqrt k:ℂ) * G d k (boundaryPoint b s) (boundaryPoint b t)

def dataError (F : FarKernel) (d a : Medium) (k : ℝ) :=
  Real.sqrt (CircularData.areaEnergy (F d k-F a k))

def separated (b ρ : ℝ) := away (boundaryPoint b) ρ

theorem boundary_continuous (b : ℝ) : Continuous (boundaryPoint b) := by
  have he : boundaryPoint b = fun s ↦
      (b*Real.cos (s/b)) • (!₂[1,0] : Plane) + (b*Real.sin (s/b)) • (!₂[0,1] : Plane) := by
    funext s
    ext i
    fin_cases i <;> simp [boundaryPoint]
  rw [he]
  fun_prop

theorem boundary_radius {b : ℝ} (hb : 0 < b) (s : ℝ) : ‖boundaryPoint b s‖ = b := by
  have he : ‖boundaryPoint b s‖^2 = b^2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_two]
    simp [boundaryPoint]
    nlinarith only [congrArg (fun t : ℝ ↦ b^2*t) (Real.sin_sq_add_cos_sq (s/b))]
  nlinarith [norm_nonneg (boundaryPoint b s)]

theorem arc_measurement {n : ℕ} {β b H W M c B C F G P ρ : ℝ}
    (hb : 1 < b) (hβ : 0 < β) (hH : 0 ≤ H) (hW : 0 ≤ W) (hM : 0 ≤ M)
    (hm : 5 ≤ order n β) (hc : 0 < c) (hF : 0 ≤ F) (hG : 0 ≤ G)
    {d a : Medium} {v : Physical} (hu : UpperPair b P d a) (hv : IsDifference v d a)
    {ι γ : OpticalComparison.Rays} {j j' : OpticalComparison.Boundary}
    (hd : Minimizing b d ι) (ha : Minimizing b a γ)
    (hi : OpticalComparison.Joint ι) (hγ : OpticalComparison.Joint γ)
    (hj : Incoming b (travel d ι) j) (hj' : Incoming b (travel a γ) j')
    (hs : Santalo b d ι j) (hs' : Santalo b a γ j')
    (hz : FlatDiagonal b (OpticalComparison.gap d a ι γ))
    {A A' r q : Phase} {R S : Signal} {k : ℝ} (hk : 1 ≤ k)
    (green : GreenKernel) (far : FarKernel)
    (hw : Regular (OpticalComparison.gap d a ι γ) M)
    (ht : HolderTop (OpticalComparison.gap d a ι γ) (n+1) β H)
    (hp : periodic2 (OpticalComparison.gap d a ι γ) (period b))
    (hB : ∀ x y, |OpticalComparison.gap d a ι γ x y| ≤ W)
    (hρ : 0 < ρ)
    (hshort : freeShort (boundaryPoint b) ρ (travel d ι))
    (hshort' : freeShort (boundaryPoint b) ρ (travel a γ))
    (h₁ : expansionOn (separated b ρ) k c B (travel d ι) A r (nearObservation green d b k) R)
    (h₂ : expansionOn (separated b ρ) k c B (travel a γ) A' q (nearObservation green a b k) S)
    (hV : Integrable (sigSq (nearObservation green d b k - nearObservation green a b k))
      (endpoints (period b)))
    (hR : remBound (period b) k C (separated b ρ) R)
    (hS : remBound (period b) k C (separated b ρ) S)
    (htransfer : measureCost (period b) (nearObservation green d b k)
      (nearObservation green a b k) ≤ (F*dataError far d a k + G/k*‖v‖)^2) :
    let m := order n β
    let D := dataError far d a k+k⁻¹
    let Z := wholeCost n β b H W M c B C F G P
    let w := OpticalComparison.gap d a ι γ
    let Y := twoNorm (period b) w
    0 < Z ∧ Y ≤ Z*(D/k + D^(m+1)) ∧ ‖v‖ ≤ Z*Y^((4:ℝ)/5) ∧
      SplitAt (period b) k D m Z w :=
  measured_phaseband hb hβ hH hW hM hm hc hF hG hu hv hd ha hi hγ hj hj' hs hs' hz
    (zero_lt_one.trans_le hk) (Real.sqrt_nonneg _) hw ht hp hB (boundary_continuous b)
    hρ hshort hshort' h₁ h₂ hV hR hS htransfer

#print axioms boundary_continuous
#print axioms boundary_radius
#print axioms arc_measurement
end Helmholtz.Simple.PhaseLift.Single
end
