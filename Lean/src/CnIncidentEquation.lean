import CnProbe

/-!
Positive-frequency direct problem. Convert the free scattered equation
to one with the full coefficient on the left and the incident forcing on
the right. This is a single incidence, before angular integration.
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


variable {H : Profile} {n : Medium} {k α : ℝ} {u p : Field}

theorem exchange_load (h : rawForced k 1 (u-p) (defect n k u)) :
    rawForced k n (u-p) (defect n k p) := by
  intro φ hφ hs
  have he :
      (fun x ↦ (u-p) x*(-lap φ x-(k:ℂ)^2*(n x:ℂ)*φ x)-defect n k p x*φ x) =
      (fun x ↦ (u-p) x*(-lap φ x-(k:ℂ)^2*((1:Medium) x:ℂ)*φ x)-defect n k u x*φ x) := by
    funext x
    simp only [Pi.sub_apply,Pi.one_apply,Complex.ofReal_one,defect]
    ring
  have hh : zeroTest
      (fun x ↦ (u-p) x*(-lap φ x-(k:ℂ)^2*((1:Medium) x:ℂ)*φ x)-defect n k u x*φ x) :=
    h φ hφ hs
  rw [← he] at hh
  exact hh

theorem incident_load (hl : Lippmann H) (hG : FreeGreen H) (hn : OriginalMedium n)
    (hk : 0 < k) (hu : OutgoingSolution n k α u) :
    rawForced k n (u-inc k α) (defect n k (inc k α)) ∧ radiates (1/k) (u-inc k α) := by
  have hs := defect_unit hn k u
  have hc := defect_continuous hn.1.continuous k hu.1.1.continuous
  have hh := (hG k hk _ (hs.square hc) hs.compact).2
  rw [← hl n hn k hk α u hu] at hh
  exact ⟨exchange_load hh.1,hh.2⟩

theorem reverse_parameter (β : ℝ) : ∃ θ : ℝ, opposite θ = β := by
  rcases le_or_gt β (2*π) with hb|hb
  · exact ⟨β-π,by rw [opposite,if_pos (by linarith)]; ring⟩
  · exact ⟨β+π,by rw [opposite,if_neg (by linarith [Real.pi_pos])]; ring⟩

theorem opposite_conj (k θ : ℝ) (x : Plane) :
    conj (inc k (opposite θ) x) = inc k θ x := by
  rw [inc,inc,opposite_projection,turn,turn,← Complex.exp_conj]
  simp [map_mul,mul_neg]

#print axioms exchange_load
#print axioms incident_load
#print axioms reverse_parameter
#print axioms opposite_conj

end Helmholtz.Direct.Comparison
end
