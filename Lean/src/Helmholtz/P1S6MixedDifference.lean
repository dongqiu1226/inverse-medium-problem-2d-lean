import Helmholtz.P1S6Quotient
import Helmholtz.P1S6Variation
import Helmholtz.P1S6DifferenceSymbol

/-! Lemma 6.3, lines 2513–2555. Class C. Sharp mixed seminorm estimates for one-sided differences of symbols. The constants have no dependence on the step size. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Difference

variable {a : ℝ → Phase E → ℝ} {N b t : ℝ}

theorem mixed_frozen (ha : ContDiff ℝ ∞ (a N)) (j n : ℕ) (u : ℝ) (x : E × E) :
    HasDerivAt (fun s => iteratedFDeriv ℝ n (frozenJet a j N s) x)
      (iteratedFDeriv ℝ n (frozenJet a (j+1) N u) x) u := by
  have h : ContDiff ℝ ∞ (bJet j (a N)) := word_smooth ha _
  have hp : ContDiff ℝ ∞ (Function.uncurry (frozenJet a j N)) :=
    h.comp ((contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_snd.comp contDiff_snd).prodMk contDiff_fst))
  refine higher n hp ?_ u x
  intro v y
  have hd := ((contDiff_infty_iff_fderiv.mp h).1 (pin v y)).hasFDerivAt.comp_hasDerivAt
    v (pin_deriv y v)
  change HasDerivAt _ (bJet (j+1) (a N) (pin v y)) v
  rw [bJet,List.replicate_succ]
  exact hd

def swept (a : ℝ → Phase E → ℝ) (m : ℕ) (N t b : ℝ) :=
  points t m (fun s => a N ∘ pin s) b

theorem swept_smooth (ha : ContDiff ℝ ∞ (a N)) (m : ℕ) :
    ContDiff ℝ ∞ (swept a m N t b) :=
  points_smooth (fun s => ha.comp (pin_smooth s)) t m b

theorem swept_bound (ha : Moderate a) (m n : ℕ) :
    ∃ (C : ℝ) (L : ℕ), 1 ≤ C ∧ ∀ N b t : ℝ, 1 ≤ N → t ≠ 0 →
    (∀ s : ℝ, 0 ≤ s → s ≤ m → |b+s*t| ≤ (N^3)⁻¹) → ∀ x : E × E,
    ‖iteratedFDeriv ℝ n (swept a m N t b) x‖ ≤ C*N^L := by
  have hm : Moderate (fun N => bJet m (a N)) := ha.ordered _
  obtain ⟨C,L,hC,h⟩ := hm.bound n
  refine ⟨C,L,hC,fun N b t hN ht hs x => ?_⟩
  rw [swept,points_iterate (fun s => (ha.smooth _ hN).comp (pin_smooth s))]
  refine estimate (f:=fun i u => iteratedFDeriv ℝ n (frozenJet a i N u) x) ht
    (fun i _ s _ _ => mixed_frozen (ha.smooth _ hN) i n _ x) ?_
  intro s hlo hhi
  exact (pin_bound (hm.smooth _ hN) (b+s*t) n x).trans (h N hN _ (hs s hlo hhi))


#print axioms mixed_frozen
#print axioms swept
#print axioms swept_smooth
#print axioms swept_bound
end Difference
end Helmholtz.Instability.P1Flow

