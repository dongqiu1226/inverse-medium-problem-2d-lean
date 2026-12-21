import Helmholtz.P1S4FreeAction
import Helmholtz.P1S4PacketBound

/-! Lemma 4.4, C. The two reference evolutions preserve the
momentum support. Each derivative in momentum costs at most one
power of the corresponding time. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric FourierTransform
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Resolvent
open Helmholtz.P1S4Amplitudes Helmholtz.P1S4Centered
open Helmholtz.P1S4Evolution Helmholtz.P1S4Profile
open scoped Real ContDiff SchwartzMap
namespace Helmholtz.P1S4FreeAction

variable {p : Plane} {a c C h R A D : ℝ} (N : Model (fun _ => a) h c C)
variable {χ : ℝ → ℝ} {q g : 𝓢(ℝ,ℂ)} {f : State}

theorem simple (ha : 0 < a) (hj : Bound (fun x => (spectral a x:ℂ)) R D)
    (hf : Scaled p h R A f) (t : ℝ) :
    Scaled p h R (2*(1+D)*A*(1+‖t‖)) (wave N.J t f) := by
  have hc := hj.clock (fun x => ⟨spectral a x,rfl⟩) t
  rw [show 2*(1+D)*A*(1+‖t‖) = 2*((1+D)*(1+‖t‖))*A by ring]
  exact hf.mul hc (wave_action N ha t f)

theorem clocked (ha : 0 < a) (H : Clock χ q g)
    {B : ℝ} (hq : Bound (fun x => q (spectral a x)) R B)
    (hg : Bound (fun x => g (spectral a x)) R D)
    (hf : Scaled p h R A f) (t : ℝ) :
    Scaled p h R (2*(1+B)*(2*D*A)*(1+‖t‖)) (evolved N q g t f) := by
  have hc := hq.clock (fun x => ⟨(q (spectral a x)).re,
    (Complex.conj_eq_iff_re.mp (H.real _)).symm⟩) t
  rw [show 2*(1+B)*(2*D*A)*(1+‖t‖) = 2*((1+B)*(1+‖t‖))*(2*D*A) by ring]
  exact (hf.mul hg (smooth_action N ha g f)).mul hc (clock_action N H ha t _)

theorem weighted (ha : 0 < a) (hh : 0 < h) (hr : 0 < R)
    (hb : Bound (response a) R D) (hf : Scaled p h R A f) :
    Weighted N p f (cost R*((1+2*D)*A)) ∧ SupMoment p (N.reference f) (cost R*((1+2*D)*A)/h) := by
  have hd := hb.nonneg
  have hA : 0 ≤ A := by obtain ⟨_,h,_⟩ := hf; exact h.nonneg
  have h₁ := (hf.mono (show A ≤ (1+2*D)*A by nlinarith)).bound hr hh
  have h₂ := ((hf.mul hb (reference N ha f)).mono
    (show 2*D*A ≤ (1+2*D)*A by nlinarith)).bound hr hh
  exact ⟨⟨h₁.1,h₂.1⟩,h₂.2⟩

#print axioms simple
#print axioms clocked
#print axioms weighted
end Helmholtz.P1S4FreeAction
end
