import CnIntrinsic
import CnUnitaryPlane

/-!
Lemmas 3.1–3.2. Classical bounded extension on a disk, stated in physical
coordinates with a compactly supported graph of 1−Δ. Compact support makes
arbitrary smooth tests legitimate. The extension estimate is independent of
the equation, the coefficient, the Fourier convention, and all frequencies.
Use Plancherel only for L¹ ∩ L², then prove the weighted Fourier bound.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison

open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball onBall ball_ae volumeFactor ball_norm)

open Helmholtz.Paper.SmoothRows Helmholtz.Concentration.LocalResolvent

open Helmholtz.Optimality.AngularParity.Disk (ballOne ball_meas)
open Helmholtz.Optimality.AngularParity.Disk.Wide (unitDisk unit_ae unit_inverse inverse_product)

open Helmholtz.Concentration (hat)
open Helmholtz.Concentration.Shortening.Rounding.Trace (powerEnergy power_nn Sobolev)

open Helmholtz.Concentration (basisVec)
open Helmholtz.WaveWindow.FirstWave.PlanarTests (line_deriv dir_off integral_direction_zero disk_integrable)
open Helmholtz.WaveWindow.FirstWave.CommonDisk
  (Exponent plane plane_cont plane_deriv coord first second pair_square pair_norm)


def GraphOne (v w : Field) : Prop :=
  ∀ φ : Field, ContDiff ℝ ∞ φ →
    (∫ x, w x*φ x) = ∫ x, v x*(φ x-lap φ x)

def DiskExtension : Prop :=
  ∀ r : ℝ, 0 < r → ∃ D : ℝ, 0 < D ∧
    ∀ u : Field, ∀ M : ℝ, WeakTwo r u M →
    ∃ v w : Field, SameDisk r u v ∧ HasCompactSupport v ∧ HasCompactSupport w ∧
      Integrable v ∧ Integrable w ∧ MemLp w 2 volume ∧
      GraphOne v w ∧ (∫ x, ‖w x‖^2) ≤ (D*M)^2

def L1Plancherel : Prop :=
  ∀ w : Field, Integrable w → MemLp w 2 volume →
    Integrable (fun ξ ↦ ‖hat w ξ‖^2) ∧
    (∫ ξ, ‖hat w ξ‖^2) = ∫ x, ‖w x‖^2

def PlaneInversion : Prop :=
  ∀ v : Field, Integrable v → Integrable (hat v) →
    v =ᵐ[volume] (fun x ↦ hat (hat v) (-x))

variable {u v w : Field} {r M : ℝ}

theorem GraphOne.symbol (h : GraphOne v w) (ξ : Plane) :
    hat w ξ = ((1+‖ξ‖^2:ℝ):ℂ)*hat v ξ := by
  let p := plane (planeExponent ξ)
  let c := ((1+‖ξ‖^2:ℝ):ℂ)
  have he : (fun x ↦ v x*(p x-lap p x)) = fun x ↦ c*(v x*p x) := by
    funext x
    unfold p c
    rw [plane_lap]
    push_cast
    ring
  have hh := h p (plane_smooth _)
  rw [he,integral_const_mul] at hh
  rw [hat_plane,hat_plane,hh]
  unfold p c
  ring

theorem GraphOne.squares (h : GraphOne v w) :
    powerEnergy 2 v = fun ξ ↦ ‖hat w ξ‖^2 := by
  funext ξ
  rw [h.symbol ξ,norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (show 0 ≤ 1+‖ξ‖^2 by positivity),mul_pow,powerEnergy,Real.rpow_two]

theorem GraphOne.energy (h : GraphOne v w) (hp : L1Plancherel) (hw : Integrable w)
    (hw₂ : MemLp w 2 volume) (hb : (∫ x, ‖w x‖^2) ≤ M^2) : Sobolev 2 v M := by
  obtain ⟨hi,hq⟩ := hp _ hw hw₂
  rw [Sobolev,h.squares]
  exact ⟨hi,hq.trans_le hb⟩

theorem hat_congr_ae (h : u =ᵐ[volume] v) : hat u = hat v := by
  funext ξ
  rw [hat,hat]
  congr 1
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

theorem compact_of_ae (hu : HasCompactSupport u) (hv : Continuous v)
    (he : u =ᵐ[volume] v) : HasCompactSupport v := by
  apply IsCompact.of_isClosed_subset (show IsCompact (tsupport u) from hu)
    (isClosed_tsupport v)
  apply closure_minimal _ (isClosed_tsupport u)
  intro x hx
  by_contra hn
  let O := (tsupport u)ᶜ ∩ (v ⁻¹' {0}ᶜ)
  have ho : IsOpen O := (isClosed_tsupport u).isOpen_compl.inter
    (isClosed_singleton.isOpen_compl.preimage hv)
  have hp := ho.measure_pos volume ⟨x,hn,hx⟩
  apply hp.ne'
  apply measure_mono_null _ (ae_iff.mp he)
  intro y hy hh
  exact hy.1 (subset_tsupport u (show u y ≠ 0 by rw [hh]; exact hy.2))

theorem SameDisk.pointwise (h : SameDisk r u v) (hu : Continuous u)
    (hv : Continuous v) (x : Plane) (hx : ‖x‖ < r) : u x = v x := by
  by_contra hn
  let O := ball r ∩ {p : Plane | u p = v p}ᶜ
  have ho : IsOpen O := Metric.isOpen_ball.inter (isClosed_eq hu hv).isOpen_compl
  have hp : 0 < volume O := ho.measure_pos volume ⟨x,mem_ball.mpr hx,hn⟩
  have hnul : ∀ᵐ y ∂volume, y ∉ O := by
    unfold SameDisk at h
    filter_upwards [h] with y hy
    exact fun hO => hO.2 (hy (mem_ball.mp hO.1))
  exact hp.ne' (by simpa using (ae_iff.mp hnul))

#print axioms GraphOne.symbol
#print axioms GraphOne.squares
#print axioms GraphOne.energy
#print axioms hat_congr_ae
#print axioms compact_of_ae
#print axioms SameDisk.pointwise

end Helmholtz.Direct.Comparison
end
