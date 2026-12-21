import Helmholtz.P1S6Backtrack
import Helmholtz.P1S6Background

/-! Lemma 6.2, lines 2310–2332. Class C. At amplitude zero the physical Hamiltonian flow on the characteristic set hits the incoming zone in uniformly bounded negative time. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))


theorem admissible_zero (bg : M.Background) : M.Admissible 1 0 := by
  constructor
  · intro z
    simpa only [medium,zero_mul,add_zero] using And.intro (bg.range z).1.le (bg.range z).2
  · intro z
    simp only [medium,push,zero_smul,zero_mul,add_zero]
    linarith [bg.radial z]
  · intro z hz
    exact (M.q_locally_zero (fun h => hz.not_ge (bg.inside z h).1) 1).1

def Char (x : E × E) : Prop := ‖x.2‖^2 = 1 + M.r x.1

theorem char_flow {x : E × E} (hx : M.Char x) (s : ℝ) :
    M.Char (M.frozen lee 1 0 s x) := by
  have h : energy M.r (M.Q 1) 0 (M.frozen lee 1 0 s x) = energy M.r (M.Q 1) 0 x :=
    M.frozen_energy lee 1 0 s x
  unfold Char at hx
  simp only [energy,medium,zero_mul,add_zero,hx,sub_self,sub_eq_zero] at h
  exact h

theorem retreat (bg : M.Background) {x : E × E} (hx : ‖x.1‖ ≤ 1/2) (hc : M.Char x) :
    ∃ s ∈ Icc (-19:ℝ) 0, ∀ y, y = M.frozen lee 1 0 s x →
      ‖y.1‖ = 5/2 ∧ inner ℝ y.1 y.2 < -(1/20) ∧ ‖y.2‖ < 2 ∧
      ∀ r ∈ Icc s 0, ‖(M.frozen lee 1 0 r x).1‖ ≤ 5/2 := by
  have hx' : x ∈ M.Layer 1 0 := by
    change |energy M.r (M.Q 1) 0 x| ≤ 1/8
    unfold Char at hc
    simp only [energy,medium,zero_mul,add_zero,hc,sub_self,abs_zero]
    norm_num
  obtain ⟨s,hs,he,hg,hh⟩ := (M.rays lee (M.admissible_zero bg)).cross_annulus ⟨x,hx'⟩ hx
  refine ⟨s,hs,fun y hy => ?_⟩
  subst y
  refine ⟨he,hg,?_,hh⟩
  have hp := M.char_flow lee hc s
  unfold Char at hp
  nlinarith [(bg.range (M.frozen lee 1 0 s x).1).2]


#print axioms admissible_zero
#print axioms Char
#print axioms char_flow
#print axioms retreat
end Model
end Helmholtz.Instability.P1Flow

