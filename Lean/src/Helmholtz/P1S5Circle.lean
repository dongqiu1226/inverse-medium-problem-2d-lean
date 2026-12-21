import Helmholtz.P1S5AngularJets

/-!
Class C. Lemma 5.9, source/main.tex 3082–3104.
Descend genuinely periodic angular derivatives to continuous functions
on the circle. The norm estimates are valid at all real angles.
-/
noncomputable section
namespace Helmholtz.P1S5Angular
open Real Function
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1200000

theorem asReal_periodic (f : Wave) : Periodic (asReal f) (2*π) := by
  intro x
  rw [asReal,asReal,AddCircle.coe_add,AddCircle.coe_period,add_zero]

theorem periodic_jet {f : ℝ → ℂ} (hp : Periodic f (2*π)) (l : ℕ) :
    Periodic (iteratedDeriv l f) (2*π) := by
  have he : (fun x => f (x+2*π)) = f := funext hp
  intro x
  have h := iteratedDeriv_comp_add_const (f:=f) (n:=l) (s:=2*π)
  rw [he] at h
  exact (congrFun h x).symm

theorem descend {f : ℝ → ℂ} (hp : Periodic f (2*π)) (hc : Continuous f) :
    ∃ w : Wave, asReal w = f := by
  have hh : Continuous hp.lift := isQuotientMap_quotient_mk'.continuous_iff.mpr hc
  exact ⟨⟨hp.lift,hh⟩,rfl⟩

theorem real_bound {w : Wave} {B : ℝ} (hb : 0 ≤ B)
    (he : ∀ θ, ‖asReal w θ‖ ≤ B) : ‖w‖ ≤ B := by
  rw [ContinuousMap.norm_le _ hb]
  intro x
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective x
  exact he t

theorem descend_stack {f : ℕ → ℝ → ℂ} {K : ℕ}
    (hp : ∀ j ≤ K+1, Periodic (f j) (2*π))
    (hc : ∀ j ≤ K+1, Continuous (f j))
    (hd : ∀ j ≤ K, ∀ θ, HasDerivAt (f j) (f (j+1) θ) θ) :
    ∃ w : ℕ → Wave, Stack w K ∧ ∀ j ≤ K+1, asReal (w j) = f j := by
  have h : ∀ j, ∃ w : Wave, j ≤ K+1 → asReal w = f j := by
    intro j
    by_cases hj : j ≤ K+1
    · obtain ⟨w,he⟩ := descend (hp j hj) (hc j hj)
      exact ⟨w,fun _ => he⟩
    exact ⟨0,fun h => (hj h).elim⟩
  choose w hw using h
  refine ⟨w,?_,hw⟩
  intro j hj θ
  rw [hw j (by omega),hw (j+1) (by omega)]
  exact hd j hj θ

#print axioms asReal_periodic
#print axioms periodic_jet
#print axioms descend
#print axioms real_bound
#print axioms descend_stack
end Helmholtz.P1S5Angular
end
