import CnSmoothGraph
import CnIntrinsic

/-!
Lemma 3.1, line 589. Pass both derivatives to an unrestricted test
function using the compact support of the spatial core alone. The
bilinear identity is needed because rawForced has no conjugation.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Direct.Cut Helmholtz.Direct.Comparison
open Helmholtz.Concentration (basisVec)
open Helmholtz.Paper.SmoothRows Helmholtz.Concentration.LocalResolvent
open Helmholtz.WaveWindow.FirstWave
open Helmholtz.WaveWindow.FirstWave.PlanarTests
  (Sample Test Regular axis dir d₀ d₁ negLap valField opField value operator value_ae op_ae
    gradient green spatialLength length_nonneg poincare source source_mem value_square_upper
    space_mass source_square_upper disk_integrable line_deriv integral_direction_zero)
namespace Helmholtz.WaveWindow.Control


variable {φ ψ : Field}

def concomitant (i : Fin 2) (φ ψ : Field) (x : Plane) :=
  dx i φ x * ψ x - φ x * dx i ψ x

def differenceTerm (i : Fin 2) (φ ψ : Field) (x : Plane) :=
  dx i (dx i φ) x * ψ x - φ x * dx i (dx i ψ) x

theorem concomitant_diff (i : Fin 2) (h : Here 7 φ) (g : ContDiff ℝ ∞ ψ)
    (x : Plane) (t : ℝ) : HasDerivAt
      (fun s : ℝ ↦ concomitant i φ ψ (x+s • basisVec i))
      (differenceTerm i φ ψ (x+t • basisVec i)) t := by
  have ha := line_deriv (h.1.differentiable (by simp)) x (basisVec i) t
  have hb := line_deriv (g.differentiable (by simp)) x (basisVec i) t
  have hc := line_deriv ((dx_smooth i h.1).differentiable (by simp)) x (basisVec i) t
  have hd := line_deriv ((dx_smooth i g).differentiable (by simp)) x (basisVec i) t
  convert! (hc.mul hb).sub (ha.mul hd) using 1
  <;> simp only [concomitant,differenceTerm,dir,dx] <;> ring

theorem twice_off (i : Fin 2) (h : Here 7 φ) {x : Plane} (hx : 7 < ‖x‖) :
    dx i (dx i φ) x = 0 := by
  have he : dx i φ =ᶠ[𝓝 x] (fun _ ↦ (0:ℂ)) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    exact h.dx_zero hy.le i
  change fderiv ℝ (dx i φ) x (basisVec i) = _
  rw [he.fderiv_eq]
  simp

theorem direction_transfer (i : Fin 2) (h : Here 7 φ) (g : ContDiff ℝ ∞ ψ) :
    zeroTest (differenceTerm i φ ψ) := by
  have hc : Continuous (concomitant i φ ψ) :=
    ((dx_smooth i h.1).continuous.mul g.continuous).sub
      (h.1.continuous.mul (dx_smooth i g).continuous)
  have hd : Continuous (differenceTerm i φ ψ) :=
    ((dx_smooth i (dx_smooth i h.1)).continuous.mul g.continuous).sub
      (h.1.continuous.mul (dx_smooth i (dx_smooth i g)).continuous)
  have hi := disk_integrable hc (fun x hx ↦ by
    simp [concomitant,h.dx_zero hx.le i,(vanishing_test h hx.le).1])
  have hj := disk_integrable hd (fun x hx ↦ by
    simp [differenceTerm,twice_off i h hx,(vanishing_test h hx.le).1])
  exact ⟨hj,integral_direction_zero (basisVec i) hi hd hj (concomitant_diff i h g)⟩

theorem sample_forced (h : Here 7 φ) (n : Medium) (k : ℝ) :
    rawForced k n φ (source n k (sampleOf h)) := by
  intro ψ hψ _
  have ht := (direction_transfer 0 h hψ).add (direction_transfer 1 h hψ)
  apply ht.change
  filter_upwards with x
  rw [Pi.add_apply,source,sample_lap,lap_dx h.1,lap_dx hψ]
  change differenceTerm 0 φ ψ x + differenceTerm 1 φ ψ x =
    φ x * (-(dx 0 (dx 0 ψ) x + dx 1 (dx 1 ψ) x) - (k:ℂ)^2*(n x:ℂ)*ψ x) -
      (-(dx 0 (dx 0 φ) x + dx 1 (dx 1 φ) x) - (k:ℂ)^2*(n x:ℂ)*φ x)*ψ x
  unfold differenceTerm
  ring

#print axioms concomitant_diff
#print axioms twice_off
#print axioms direction_transfer
#print axioms sample_forced

end Helmholtz.WaveWindow.Control
end
