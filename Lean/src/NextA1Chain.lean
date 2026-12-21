import ScThreeLegs

/-! The three-ray separation is fixed before choosing the angular boxes, the
bandwidths of the two multipliers, and the two moving media. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Early

open Set
open Helmholtz.Concentration hiding Plane
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

structure ChainReady (w : Fn) (Z : Set Phase) (T r : ℝ) : Prop where
  pos : 0 < r
  gap : ∃ d : ℝ, 64*r ≤ d ∧ ∀ Q ∈ tests Z T, ∀ L R,
    broken w d Q L R → d ≤ dist L.1 R.1 ∨ d ≤ ‖L.2 + R.2‖

variable {w : Fn} {Z : Set Phase} {T r r' : ℝ}

theorem ChainReady.shrink (H : ChainReady w Z T r) (hr : 0 < r') (hrs : r' ≤ r) :
    ChainReady w Z T r' := by
  obtain ⟨d,hd,h⟩ := H.gap
  exact ⟨hr,d,by linarith,h⟩

theorem robust_radius (hf : CompleteFlow w) (hd : ContDiff ℝ 1 w)
    (hw : ∀ x, 0 < w x) (hz : IsCompact Z) (he : ∀ z ∈ Z, 0 < sampledEnergy w z)
    (T : ℝ) : ∃ r > 0, ChainReady w Z T r := by
  obtain ⟨d,hd,h⟩ := test_gap hf (hd.differentiable one_ne_zero) hw hz he T
  exact ⟨d/64,by positivity,by exact ⟨by positivity,d,by linarith,h⟩⟩

end Helmholtz.Nontrapping.ShellGain.Early
end
