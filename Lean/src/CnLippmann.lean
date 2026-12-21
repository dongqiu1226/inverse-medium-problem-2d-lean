import CnGreenIntegrability

/-!
The only fixed-medium input in this file is the classical volume equation
for a single plane incidence. Extend it to the exact normalized Herglotz
superposition by Fubini. No uniform estimate or two-medium identity is part
of the classical input.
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


def Lippmann (H : Profile) : Prop :=
  ∀ n : Medium, OriginalMedium n → ∀ k : ℝ, 0 < k →
  ∀ (α : ℝ) (w : Field), OutgoingSolution n k α w →
    w-inc k α = freeField H k (defect n k w)

variable {H : Profile} {F : Forward} {n : Medium} {k : ℝ} {U : TotalField}

theorem integrated_green (h : Nicholson H) (d : Relations H)
    (hk : 0 < k) (hn : OriginalMedium n) (hc : Continuous (Function.uncurry U))
    (g : CircleL2) (x : Plane) :
    freeField H k (defect n k (synthesisValue U g)) x =
      averageTurn (fun θ ↦ freeField H k (defect n k (fun y ↦ U y θ)) x) g := by
  let a := fun y ↦ freeKernel H k x y*((k:ℂ)^2*((n y:ℂ)-1))
  have ha : Integrable a := weighted_kernel h d hk hn x
  have hs : ∀ y, 1 < ‖y‖ → a y = 0 := fun y hy ↦ by simp [a,hn.2.2 y hy]
  have he := multiplier_swap hc zero_le_one ha hs g
  simpa only [a,freeField,defect,mul_assoc] using he

theorem average_scattered (hc : Continuous (Function.uncurry U))
    (k : ℝ) (g : CircleL2) (x : Plane) :
    averageTurn (fun θ ↦ scatter k U θ x) g =
      (synthesisValue U g - planeWaves k g) x := by
  have h₁ : Continuous (U x) := hc.comp (continuous_const.prodMk continuous_id)
  have h₂ : Continuous (incoming k x) :=
    (incident_joint k).comp (continuous_const.prodMk continuous_id)
  rw [← incoming_eq]
  exact averageTurn_sub h₁ h₂ g

theorem superposed_lippmann (h : Nicholson H) (d : Relations H) (hl : Lippmann H)
    (hk : 0 < k) (hn : OriginalMedium n) (hu : Observes F n k U)
    (g : CircleL2) :
    synthesisValue U g-planeWaves k g =
      freeField H k (defect n k (synthesisValue U g)) := by
  funext x
  rw [← average_scattered hu.1,integrated_green h d hk hn hu.1]
  congr 1
  funext θ
  exact congrFun (hl n hn k hk θ _ (hu.2 θ).1) x

theorem outgoing_response (h : Nicholson H) (d : Relations H)
    (hl : Lippmann H) (hG : FreeGreen H)
    (hk : 0 < k) (hn : OriginalMedium n) (hu : Observes F n k U)
    (g : CircleL2) :
    rawForced k 1 (synthesisValue U g-planeWaves k g)
      (defect n k (synthesisValue U g)) ∧
    radiates (1/k) (synthesisValue U g-planeWaves k g) := by
  have he := superposed_lippmann h d hl hk hn hu g
  have hs := defect_unit hn k (synthesisValue U g)
  have hc := defect_continuous hn.1.continuous k (synthesis_cont hu.1 g)
  rw [he]
  exact (hG k hk _ (hs.square hc) hs.compact).2

#print axioms integrated_green
#print axioms average_scattered
#print axioms superposed_lippmann
#print axioms outgoing_response

end Helmholtz.Direct.Comparison
end
