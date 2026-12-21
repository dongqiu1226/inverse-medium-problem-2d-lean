import Helmholtz.P1S4AdjointRow
import Helmholtz.P1S4PacketFreeze
import Helmholtz.P1S4WaveCFC

/-! Lemma 4.4, C. A jointly continuous representative of
the adjoint solution. The bound is independent of time, and
there is no input assumption on pointwise propagation. -/
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Rows Helmholtz.P1S4Resolvent Helmholtz.P1S4Calculus
open Helmholtz.P1S4Evolution Helmholtz.P1S4Profile
open scoped Real SchwartzMap
namespace Helmholtz.P1S4Actual

variable {b : Symbol} {A R c C h : ℝ} {χ : ℝ → ℝ}
variable {q g : 𝓢(ℝ,ℂ)} {m : Plane → ℝ}

def ContinuousThree (F : Single) : Prop :=
  Continuous (fun z : Pair × ℝ => F z.1.1 z.1.2 z.2)

theorem smooth_bound (g : 𝓢(ℝ,ℂ)) :
    ∃ B : ℝ, 0 < B ∧ ∀ J : Op, ‖P1S4Evolution.smooth J g‖ ≤ B := by
  obtain ⟨D,hD,hg⟩ := g.decay 0 0
  refine ⟨1+D,by positivity,?_⟩
  intro J
  apply norm_cfc_le (by positivity)
  intro z _
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  simpa using hg z.re

def rowCost (c C A R B : ℝ) :=
  constant c C * (B*(A*R*Real.sqrt P1S4Mean.unitArea))

theorem solution (hb : Budget (lift b) A R) (hh : 0 < h)
    (H : Clock χ q g) (L : Model m h c C) {B : ℝ} (hB : ‖P1S4Evolution.smooth L.J g‖ ≤ B) :
    ∃ F : Single, ContinuousThree F ∧
      (∀ p t, ⇑(propagator L.J χ h (-h*tau t) (packet hb hh p)) =ᵐ[volume]
        (fun y => F p y t)) ∧
      ∀ p y t, h^2 * ‖F p y t‖ ≤ rowCost c C A R B := by
  obtain ⟨r,hr⟩ := L.read hh
  refine ⟨fun p y t => inner ℂ (r y) (evolved L q g (tau t) (packet hb hh p)),?_,?_,?_⟩
  · have hp : Continuous (packet hb hh) := (P1S4Embed.smooth_row _ _ _).continuous
    have hu := wave_continuous (P1S4Evolution.smooth L.J q)
    have hv := hr.continuous
    unfold ContinuousThree evolved tau
    fun_prop
  · intro p t
    rw [H.factor L.adjoint hh]
    exact hr.acts _
  intro p y t
  have hd := constant_nonneg L.lower C
  have h₁ := (norm_nonneg _).trans hB
  have hw := wave_norm (H.self L.adjoint) (tau t)
  have hv : ‖evolved L q g (tau t) (packet hb hh p)‖ ≤
      B * (A*R*Real.sqrt P1S4Mean.unitArea/h) := by
    unfold evolved
    refine (le_opNorm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hw).trans ?_)
    exact (le_opNorm _ _).trans (mul_le_mul hB (packet_norm hb hh p) (norm_nonneg _) h₁)
  refine (mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
    (mul_le_mul (hr.bound y) hv (norm_nonneg _) (by positivity))) (sq_nonneg _)).trans_eq ?_
  unfold rowCost
  field_simp

#print axioms smooth_bound
#print axioms solution
end Helmholtz.P1S4Actual
end
