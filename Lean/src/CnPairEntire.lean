import CnHarmonicChoice

/-!
Proposition 3.3 lines 679–689. One and the same pair of entire solutions
will be used on the large circle and throughout the real frequency interval.
Evaluate the contrast form at zero using a.e. agreement on B₆.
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


def scalar (n m : Medium) (U V : ℂ → Field) (z : ℂ) := pair n m (U z) (V z)

variable {n m : Medium} {B D T : ℝ} {U V : ℂ → Field} {u v : Field}

theorem scalar_entire (hn : OriginalMedium n) (hm : OriginalMedium m)
    (h₁ : ∀ x, |n x-1| ≤ B) (h₂ : ∀ x, |m x-1| ≤ B)
    (hu : EntireFamily n u D T U) (hv : EntireFamily m v D T V) :
    Differentiable ℂ (scalar n m U V) := by
  obtain ⟨P,hP⟩ := interaction_form hn hm h₁ h₂
  obtain ⟨hc,hd,_⟩ := hu
  obtain ⟨hf,hg,_⟩ := hv
  have he : scalar n m U V =
      fun z ↦ P (LiftedDisk U hc z) (LiftedDisk V hf z) := by
    funext z
    rw [hP,LiftedDisk,LiftedDisk,interaction_disk hn hm]
    rfl
  rw [he]
  exact (P.differentiable.comp hd).clm_apply hg

theorem scalar_initial {ξ : Plane} (hn : OriginalMedium n) (hm : OriginalMedium m)
    (hu : EntireFamily n (harmonicLeft ξ) D T U)
    (hv : EntireFamily m (harmonicRight ξ) D T V) :
    scalar n m U V 0 = ((2*π:ℝ):ℂ)*hat (contrast n m) ξ := by
  obtain ⟨_,_,h₁,_⟩ := hu
  obtain ⟨_,_,h₂,_⟩ := hv
  have h₀ : ((2*π:ℝ):ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2*π:ℝ) ≠ 0)
  rw [scalar,spatial_plane hn hm,hat,mul_inv_cancel_left₀ h₀]
  apply integral_congr_ae
  filter_upwards [h₁,h₂] with x hx hy
  rcases lt_or_ge ‖x‖ 6 with h|h
  · rw [contrastWeight,hx h,hy h,contrast,← exact_phase]
    ring
  · simp [contrastWeight,contrast,hn.edge (by linarith : 1 ≤ ‖x‖),
      hm.edge (by linarith : 1 ≤ ‖x‖)]

theorem choose_pair {A : Set Medium} (h : SolvesEntire A D T)
    (hn : n ∈ A) (hm : m ∈ A) (ξ : Plane) :
    ∃ U V : ℂ → Field, EntireFamily n (harmonicLeft ξ) D T U ∧
      EntireFamily m (harmonicRight ξ) D T V := by
  obtain ⟨h₁,h₂⟩ := both_harmonic ξ
  obtain ⟨U,hU⟩ := h n hn _ (plane_mem _) h₁
  obtain ⟨V,hV⟩ := h m hm _ (plane_mem _) h₂
  exact ⟨U,V,hU,hV⟩

#print axioms scalar_entire
#print axioms scalar_initial
#print axioms choose_pair

end Helmholtz.Direct.Comparison
end
