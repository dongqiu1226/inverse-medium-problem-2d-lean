import Helmholtz.P1S4FreeCost
import Helmholtz.P1S4PointFinal

/-! Lemma 4.4, C. A packet estimate uniform in the semiclassical
parameter, the mass, the center and the rescaled time. All reference
moments are consequences of compact Fourier support and one derivative. -/
noncomputable section
open Set Filter Topology MeasureTheory
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Resolvent
open Helmholtz.P1S4Amplitudes Helmholtz.P1S4Centered
open Helmholtz.P1S4Evolution Helmholtz.P1S4Profile
open Helmholtz.P1S4Calculus
open scoped Real ContDiff SchwartzMap
namespace Helmholtz.P1S4FreeAction

variable {p : Plane} {a c C h R A E : ℝ}
variable {χ : ℝ → ℝ} {q g : 𝓢(ℝ,ℂ)} {f : State}

theorem uniform_orbit (H : Clock χ q g) (hc : 0 < c) (C : ℝ)
    (hr : 0 < R) (hA : 0 ≤ A) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {a h : ℝ} {p : Plane} {f : State}
      (N : Model (fun _ => a) h c C), 0 < h → Scaled p h R A f →
      Orbit N p f D ∧ ∀ t : ℝ, Orbit N p (evolved N q g t f) (D*(1+‖t‖)) ∧
        SupMoment p (N.reference (evolved N q g t f)) (D*(1+‖t‖)/h) := by
  obtain ⟨B,hB,hb⟩ := uniform_spectral hc C R (q.smooth _)
  obtain ⟨D,hD,hd⟩ := uniform_spectral hc C R (g.smooth _)
  obtain ⟨J,hJ,hj⟩ := uniform_spectral hc C R (k:=fun t => (t:ℂ)) Complex.ofRealCLM.contDiff
  obtain ⟨W,hW,hw⟩ := uniform_response hc C R
  let Y := A+2*(1+B)*(2*D*A)
  have hy : A ≤ Y := le_add_of_nonneg_right (by positivity)
  have hz : 2*(1+B)*(2*D*A) ≤ Y := le_add_of_nonneg_left hA
  have hk := cost_pos hr
  refine ⟨charge R W J * Y,by unfold charge Y; positivity,?_⟩
  intro a h p f N hh hf
  have ha : a ∈ Icc c C := N.bounds 0
  have hp := hc.trans_le ha.1
  refine ⟨(measured N hp hh hr (hw a ha) (hj a ha) (hf.mono hy)).1,?_⟩
  intro t
  rw [mul_assoc]
  exact measured N hp hh hr (hw a ha) (hj a ha)
    ((clocked N hp H (hb a ha) (hd a ha) hf t).mono
      (mul_le_mul_of_nonneg_right hz (by positivity)))

theorem uniform_freezing (H : Profile χ) (hc : 0 < c) (C : ℝ)
    (hr : 0 < R) (hA : 0 ≤ A) (he : 0 ≤ E) :
    ∃ Z : ℝ, 0 < Z ∧ ∀ {a h : ℝ} {m : Plane → ℝ} {p : Plane} {f : State}
      (L : Model m h c C) (N : Model (fun _ => a) h c C), 0 < h →
      Scaled p h R A f → (∀ x, |m x-a| ≤ E*‖x-p‖) →
      ∀ (s : ℝ) {F G : Plane → ℂ}, Continuous F → Continuous G →
        ⇑(propagator L.J χ h (-h*s) f) =ᵐ[volume] F →
        ⇑(propagator N.J χ h (-h*s) f) =ᵐ[volume] G →
        ∀ y, h^2 * ‖F y-G y‖ ≤ Z*h*(1+‖s‖)^2 := by
  obtain ⟨q,g,hg⟩ := H.clock
  obtain ⟨D,hD,hd⟩ := uniform_orbit hg hc C hr hA
  let Z := freezeCost c C q g * E * D
  refine ⟨1+|Z|,by positivity,?_⟩
  intro a h m p f L N hh hf hm s F G hF hG h₁ h₂ y
  obtain ⟨ha,hb⟩ := hd N hh hf
  refine (L.freezing N hg hh ha (fun t => (hb t).1) (fun t => (hb t).2)
    hD he hm s hF hG h₁ h₂ y).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((le_abs_self Z).trans (le_add_of_nonneg_left zero_le_one)) hh.le) (sq_nonneg _)

#print axioms uniform_orbit
#print axioms uniform_freezing
end Helmholtz.P1S4FreeAction
end
