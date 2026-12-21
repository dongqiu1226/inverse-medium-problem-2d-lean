import Helmholtz.P1S6AxisRigid
import Helmholtz.P1S6AxisStrip

/-! Lemma 6.2, lines 2224–2237, 2434–2458. Class C. Any signed segment in the horizontal interval has a physical lift inside the strip. The end state is not postulated. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))


variable {e d : E} {a b w c s : ℝ}

theorem lift_segment (hs : M.Channel e d a b w c) {x : E × E} (hx : M.Char x)
    (hu : InStrip e d x.1 a b w) (hp : c ≤ |inner ℝ e x.2|)
    (hv : inner ℝ e x.1 + 2 * inner ℝ e x.2 * s ∈ Ioo a b) :
    ∀ r ∈ uIcc 0 s, InStrip e d (M.frozen lee 1 0 r x).1 a b w ∧
        inner ℝ e (M.frozen lee 1 0 r x).2 = inner ℝ e x.2 ∧
        inner ℝ e (M.frozen lee 1 0 r x).1 = inner ℝ e x.1 + 2 * inner ℝ e x.2 * r := by
  let g := fun t => M.frozen lee 1 0 t x
  let X := fun t => inner ℝ e (g t).1
  let Y := fun t => inner ℝ d (g t).1
  let P := fun t => inner ℝ e (g t).2
  have hg : g 0 = x := M.frozen_init lee 1 0 x
  have h₁ : X 0 = inner ℝ e x.1 := by unfold X;rw [hg]
  have h₂ : P 0 = inner ℝ e x.2 := by unfold P;rw [hg]
  have h₃ : |Y 0| ≤ w := by unfold Y;rw [hg];exact hu.2.le
  have hin (r : ℝ) (hr : r ∈ uIcc 0 s) : X 0 + 2*P 0*r ∈ Ioo a b := by
    rw [h₁,h₂]
    rcases mem_uIcc.mp hr with hr|hr <;> rcases le_total 0 (inner ℝ e x.2) with hh|hh
    all_goals constructor <;> nlinarith [hr.1,hr.2,hu.1.1,hu.1.2,hv.1,hv.2]
  have hy : Continuous Y := continuous_iff_continuousAt.mpr fun r =>
    (M.axis_pos lee d x r).continuousAt
  have h₄ : c ≤ |P 0| := by rwa [h₂]
  have hr := Axis.rigid isPreconnected_uIcc left_mem_uIcc h₄ h₃
    (M.axis_pos lee e x) hy (M.axis_mom lee e x) hin
    (fun r => M.transverse_edge hs (M.char_flow lee hx r))
    (fun r ha hb => hs.flat _ ⟨ha,hb⟩)
  intro r ht
  obtain ⟨hw,hp',he⟩ := hr r ht
  change X r = X 0 + 2 * P 0 * r at he
  have hh : X r ∈ Ioo a b := by rw [he];exact hin r ht
  rw [h₁,h₂] at he
  exact ⟨⟨hh,hw⟩,hp'.trans h₂,he⟩


#print axioms lift_segment
end Model
end Helmholtz.Instability.P1Flow

