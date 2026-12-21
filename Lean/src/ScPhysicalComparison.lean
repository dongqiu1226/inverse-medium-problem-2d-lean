import ScTransportEnergy

/-!
Paper 4.7, lines 1137–1163. All estimates before
projection in the C^{1,1} branch, relative to 2.2,
4.3, 4.5 and the two Fourier splits.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.AngularRows
open Helmholtz.Direct.Cut Helmholtz.Radial.Circle
open Helmholtz.Paper.SmoothRows
open ContinuousLinearMap


variable {m n q : Medium} {r s t : RowFamily} {u v : Total}
variable {e : ℕ → CircleL2} {f z : Signal}
variable {k h L a C D S : ℝ} {R : Resolvent} {Q Q₀ W : Op} {K : SpatialKernel}

/-- Only the low-frequency Duhamel integral remains after this step.
The sign here is opposite to the paper's D because the column is
smooth minus original, and the input contains the conjugate field. -/
theorem physical_comparison (he : circleBasis e) (rev : Bool)
    (hh : 0 < h) (hu : h ≤ 1) (hk : 0 < k) (hc : 0 ≤ C) (hS : 0 ≤ S)
    (hL : a ≤ L) (hR : cutResolvent R m k a L)
    (htu : totalSolution n k u) (htv : totalSolution m k v)
    (ho : ∀ x : Plane, a < ‖x‖ → m x = n x)
    (hr : ∀ x, ‖x‖ ≤ L → anglesOf u r x) (hs : ∀ x, ‖x‖ ≤ L → anglesOf v s x)
    (hr' : boundedRow (diskRow L r)) (hs' : rowControl (diskRow L s) C)
    (ht : rowControl t C)
    (hV : ColumnBound (diskRow L s) (C*h^(1/2:ℝ)))
    (hΔ : ColumnBound (diskRow L s-diskRow L r) (C*h^(23/16:ℝ)))
    (hp : ‖outgoing k R‖ ≤ C*h^(-1:ℝ)) (p : Weights m)
    (hgap : ‖outgoing k R-energyJ p (energyOf h k) W‖ ≤ C)
    (hQ : spatial (fun x ↦ m x - n x) Q) (hQ₀ : spatial q Q₀)
    (hb : ‖Q‖ ≤ C*(radius h)^2) (hb₀ : ‖Q₀‖ ≤ C*h^(31/16:ℝ))
    (hhigh : ‖Q-Q₀‖ ≤ C*h^2)
    (hW : kernelAction W K)
    (hk' : Continuous (Function.uncurry (lowKernel (energyOf h k) m q K)))
    (hD : ∀ x y, ‖lowKernel (energyOf h k) m q K x y‖ ≤ D)
    (hf : ‖f-z‖ ≤ C*h^(1/4:ℝ)*S) (hz : ‖z‖ ≤ C*S) :
    ‖orderedInteraction rev (diskRow L s-diskRow L r) t f -
        orderedInteraction rev (lowRow L (energyOf h k) m q K s) t z‖ ≤
      smoothCost C*h^(3/2:ℝ)*S := by
  obtain ⟨X,hx⟩ := row_operator_exists hr'
  obtain ⟨Y,hy⟩ := row_operator_exists hs'.1
  have hphys := smooth_resolvent hk hL hR htu htv ho hr hs hx hQ
  obtain ⟨hrow,hzero,hmatch⟩ := energy_row hW hQ₀ p hk' hD hs' hy
  have hcol := low_column hh hu hc hp hgap hb hb₀ hhigh hx hy hs'.1
    hr' hV hΔ hrow hzero hphys hmatch
  exact split_estimate he hh hu hc hS (row_sub hs'.1 hr') hrow ht hΔ hcol hf hz rev

#print axioms physical_comparison

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
