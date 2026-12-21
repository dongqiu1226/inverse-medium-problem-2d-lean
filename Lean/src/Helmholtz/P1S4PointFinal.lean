import Helmholtz.P1S4ClockDiff
import Helmholtz.P1S4PointDiff

/-! Lemma 4.4, C. Pointwise freezing by a bounded clock.
The input moments use the physical coordinates and may be tested
around any p. The resulting order is exactly the one needed for
the integrated short-time estimate. -/
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Evolution Helmholtz.P1S4Profile
open Helmholtz.P1S4Calculus
open scoped Real SchwartzMap
namespace Helmholtz.P1S4Resolvent

variable {p : Plane} {m n : Plane → ℝ} {h c C : ℝ} {f : State} {D E : ℝ}
variable {χ : ℝ → ℝ} {q g : 𝓢(ℝ,ℂ)}
variable (L : Model m h c C) (N : Model n h c C)

def freezeCost (c C : ℝ) (q g : 𝓢(ℝ,ℂ)) :=
  constant c C * (price g + price q) * bulkCost c C + pointCost c C

theorem point_nonneg (hc : 0 < c) (hC : 0 < C) : 0 ≤ pointCost c C := by
  have hr := readCost_nonneg hc C hC
  unfold pointCost
  positivity

theorem Model.freezing (H : Clock χ q g) (hh : 0 < h)
    (hf : Orbit N p f D)
    (hg : ∀ t : ℝ, Orbit N p (evolved N q g t f) (D*(1+‖t‖)))
    (hsup : ∀ t : ℝ, SupMoment p (N.reference (evolved N q g t f)) (D*(1+‖t‖)/h))
    (hd : 0 ≤ D) (he : 0 ≤ E) (hm : ∀ x, |m x-n x| ≤ E*‖x-p‖) (s : ℝ)
    {F G : Plane → ℂ} (hc : Continuous F) (hc' : Continuous G)
    (hF : ⇑(propagator L.J χ h (-h*s) f) =ᵐ[volume] F)
    (hG : ⇑(propagator N.J χ h (-h*s) f) =ᵐ[volume] G)
    (x : Plane) :
    h^2 * ‖F x-G x‖ ≤ freezeCost c C q g * E * D * h * (1+‖s‖)^2 := by
  rw [H.factor L.adjoint hh] at hF
  rw [H.factor N.adjoint hh] at hG
  have h₁ : Weighted N p (evolved N q g s f) (D*(1+‖s‖)) := by
    simpa only [P1S4Evolution.zero,norm_zero,add_zero,mul_one] using! hg s 0
  have h₂ := L.compare N hh h₁.1 h₁.2 (hsup s) he hm (evolved L q g s f) hc hc' hF hG x
  have ha := constant_nonneg L.lower C
  have hp := point_nonneg L.lower L.upper
  have h₃ := L.clock_diff N H hf hg hd he hm s
  have h₄ : 1+‖s‖ ≤ (1+‖s‖)^2 := by nlinarith [norm_nonneg s]
  refine (mul_le_mul_of_nonneg_left (h₂.trans (add_le_add
    (mul_le_mul_of_nonneg_left h₃ (by positivity))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h₄ hd) (by positivity)) hh.le))) (sq_nonneg _)).trans_eq ?_
  unfold freezeCost
  field_simp

#print axioms point_nonneg
#print axioms Model.freezing
end Helmholtz.P1S4Resolvent
end
