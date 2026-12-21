import ScTransportRow

/-!
Lemma 4.7, lines 1150–1163. The kernel used after
frequency splitting includes E, the two inverse square
roots and the low perturbation.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.AngularRows
open Helmholtz.Direct.Cut Helmholtz.Radial.Circle
open Helmholtz.Paper.SmoothRows
open ContinuousLinearMap


def energyJ {m : Medium} (p : Weights m) (E : ℝ) (W : Op) :=
  (E:ℂ) • p.B.comp (W.comp p.B)

def lowKernel (E : ℝ) (m q : Medium) (K : SpatialKernel) (x y : Plane) :=
  (E:ℂ) * ((((Real.sqrt (m x))⁻¹:ℝ):ℂ) *
    (K x y * (((Real.sqrt (m y))⁻¹:ℝ):ℂ))) * (q y:ℂ)

def lowRow (L E : ℝ) (m q : Medium) (K : SpatialKernel) (s : RowFamily) :=
  diskRow L (transportRow (lowKernel E m q K) (diskRow L s))

variable {K : SpatialKernel} {W Q : Op} {m q : Medium}
variable {Y : Synthesis} {s : RowFamily} {L E C D : ℝ}

theorem multiply_input (hw : kernelAction W K) (hq : spatial q Q) :
    kernelAction (W.comp Q) (fun x y ↦ K x y * (q y:ℂ)) := by
  intro f
  filter_upwards [hw (Q f)] with x hx
  have he : (fun y : Plane ↦ K x y * Q f y) =ᵐ[volume]
      fun y ↦ K x y * (q y:ℂ) * f y := by
    filter_upwards [hq f] with y hy
    rw [hy,mul_assoc]
  exact ⟨hx.1.congr he,hx.2.trans (integral_congr_ae he)⟩

theorem multiply_output (hw : kernelAction W K) (hq : spatial q Q) :
    kernelAction (Q.comp W) (fun x y ↦ (q x:ℂ) * K x y) := by
  intro f
  filter_upwards [hw f,hq (W f)] with x hx hy
  simp only [mul_assoc]
  refine ⟨hx.1.const_mul _,?_⟩
  rw [comp_apply,hy,hx.2,integral_const_mul]

theorem energy_kernel (hw : kernelAction W K) (hq : spatial q Q) (p : Weights m)
    (E : ℝ) :
    kernelAction ((energyJ p E W).comp Q) (lowKernel E m q K) :=
  multiply_input (scale_kernel (multiply_output
    (multiply_input hw p.inverse) p.inverse) (E:ℂ)) hq

theorem energy_row (hw : kernelAction W K) (hq : spatial q Q) (p : Weights m)
    (hk : Continuous (Function.uncurry (lowKernel E m q K)))
    (hb : ∀ x y, ‖lowKernel E m q K x y‖ ≤ D)
    (hs : rowControl (diskRow L s) C) (hy : Represents Y (diskRow L s)) :
    boundedRow (lowRow L E m q K s) ∧
      (∀ x, L < ‖x‖ → lowRow L E m q K s x = 0) ∧
      rowMatches L (lowRow L E m q K s) ((energyJ p E W).comp (Q.comp Y)) := by
  have h := disk_row_l1 hs
  exact ⟨transport_disk hk hb h L,fun x hx ↦ disk_zero (not_le.mpr hx),
    transport_matches hk hb h (energy_kernel hw hq p E) hy L⟩

#print axioms multiply_input
#print axioms multiply_output
#print axioms energy_kernel
#print axioms energy_row

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
