import Helmholtz.P1S4OrbitFree

/-! Lemma 4.4, C. A common L² moment constant for the initial
packet, its reference evolution and the pointwise reference term. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric FourierTransform
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Resolvent
open Helmholtz.P1S4Amplitudes Helmholtz.P1S4Centered
open Helmholtz.P1S4Evolution Helmholtz.P1S4Profile
open scoped Real ContDiff SchwartzMap
namespace Helmholtz.P1S4FreeAction

variable {p : Plane} {a c C h R A D E : ℝ} (N : Model (fun _ => a) h c C)
variable {χ : ℝ → ℝ} {q g : 𝓢(ℝ,ℂ)} {f : State}

def charge (R D E : ℝ) := cost R*(1+2*D)*(2*(1+E))

theorem measured (ha : 0 < a) (hh : 0 < h) (hr : 0 < R)
    (hb : Bound (response a) R D) (hj : Bound (fun x => (spectral a x:ℂ)) R E)
    (hf : Scaled p h R A f) :
    Orbit N p f (charge R D E*A) ∧
      SupMoment p (N.reference f) (charge R D E*A/h) := by
  have hd := hb.nonneg
  have he := hj.nonneg
  have hc := cost_pos hr
  have hA : 0 ≤ A := by obtain ⟨_,h,_⟩ := hf; exact h.nonneg
  constructor
  · intro τ
    rw [show charge R D E*A*(1+‖τ‖) = cost R*((1+2*D)*(2*(1+E)*A*(1+‖τ‖))) by
      unfold charge; ring]
    exact (weighted N ha hh hr hb (simple N ha hj hf τ)).1
  have h₁ := (weighted N ha hh hr hb hf).2
  filter_upwards [h₁] with x hx
  apply hx.trans
  apply div_le_div_of_nonneg_right _ hh.le
  rw [← mul_assoc,charge]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
    (by linarith)) hA

#print axioms measured
end Helmholtz.P1S4FreeAction
end
