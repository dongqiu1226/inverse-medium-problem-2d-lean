import FinishB3Coefficients
import HourBJoint
import HourBVolume
import HourEBoundary

/-! Both errors are actual differences from the unsmoothed WKB profiles.
The quantities are invariant under changes of the auxiliary survey prices. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Uniform
open Set
open Helmholtz.Data (Medium)
open Helmholtz.Interfaces (SimpleFamily)
open Helmholtz.Simple.PhaseLift (Phase)
open Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.OpticalComparison (period)
open Helmholtz.Paper.Stationary (interior BoundedProbe)
open Helmholtz.Paper.WKB (restored)
open Incoming.Boundary (Collar reference)
open Defect (pole)
open scoped Real
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 2048

variable {S : Set Medium} {hs : SimpleFamily S} {γ : ℝ}

def boundaryBase (s : Survey) (n : Medium) : Phase :=
  fun u t => (s.model n).base (pole s u) t

def boundaryCorrection (s : Survey) (n : Medium) : Phase :=
  fun u t => (s.model n).correction (pole s u) t

def Remainders (d : Collar hs γ) (o : Observation) (C B : ℝ) (n : Medium) (k : ℝ) :=
  let s := reference d
  BoundedProbe (bulk s o n k) B ∧
  Columns.hs (interior 1) (perimeter s) (bulk s o n k-corrected s n k) ≤
    C*k⁻¹*Real.sqrt (k⁻¹) ∧
  remBound (period s.b) k C (separated s.b (4*(layout d).r))
    (restored k (times s n) (boundaryBase s n) (boundaryCorrection s n)
      (nearObservation o.green n s.b k))

theorem Remainders.grow {d : Collar hs γ} {n : Medium} {k C B C' B' : ℝ} {o : Observation}
    (h : Remainders d o C B n k) (hk : 0 < k) (hc : 0 ≤ C) (h₁ : C ≤ C') (h₂ : B ≤ B') :
    Remainders d o C' B' n k :=
  ⟨⟨h.1.1,fun x t => (h.1.2 x t).trans h₂⟩,
    h.2.1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₁ (inv_nonneg.mpr hk.le)) (Real.sqrt_nonneg _)),
    h.2.2.1,h.2.2.2.trans (pow_le_pow_left₀ (div_nonneg hc hk.le)
      (div_le_div_of_nonneg_right h₁ hk.le) 2)⟩

end Helmholtz.Simple.Upper.Uniform
end
