import P1S5Actual
import P1S5Control

/-!
Class C. Lemma 5.9, source/main.tex 3092–3104.
In the angular recursion coefficient n (starting at zero) has at least
J+1 derivatives left. The loss of two derivatives per preceding order
closes the full triangular array of the field.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.Concentration.MetricPair Real Set Function
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1350000

abbrev Prefix := ℕ → ℕ → Wave

def retained (J n : ℕ) := J+1+2*(J-(n+1))
def required (J n : ℕ) := n+retained J n+1

def lowerJet (U : Prefix) (n : ℕ) (θ : ℝ) : AngularJet :=
  fun i => if i.1 < n then -asReal (project false (U i.1 i.2)) θ else 0

def Graded (U : Prefix) (J n : ℕ) (h α B τ : ℝ) :=
  ∀ j < n, Stack (U j) (retained J j) ∧
    Size (U j) (retained J j+1) h (weight α j 0+1/2) (B*τ)

variable {J n j q D : ℕ} {h α B τ : ℝ} {U : Prefix}

theorem needed (hn : n < J) : required J n ≤ 3*J := by
  unfold required retained
  omega

theorem allowed (hn : n < J) (hj : j < n) (hq : j+q ≤ required J n) :
    q ≤ retained J j := by
  unfold required retained at *
  omega

theorem lower_periodic (U : Prefix) (n : ℕ) : Periodic (lowerJet U n) (2*π) := by
  intro t
  funext i
  simp only [lowerJet,asReal_periodic _ t]

theorem lower_cont (U : Prefix) (n D : ℕ) : CJet (lowerJet U n) D := by
  intro j q _
  by_cases hj : j < n
  · simp only [lowerJet,hj,if_true]
    exact (asReal_continuous _).neg
  simp only [lowerJet,hj,if_false]
  exact continuous_const

theorem Graded.chain (hU : Graded U J n h α B τ) (hn : n < J) :
    JetChain (lowerJet U n) (required J n) := by
  intro j q hq θ
  by_cases hj : j < n
  · have hr := allowed hn hj (q:=q+1) (by omega)
    have hs := (hU j hj).1
    simp only [lowerJet,hj,if_true]
    exact (((hs q (by omega)).angle (hs (q+1) hr) false) θ).neg
  simp only [lowerJet,hj,if_false]
  exact hasDerivAt_const _ _

theorem Graded.budget (hU : Graded U J n h α B τ) (hn : n < J)
    (hh : 0 < h) (hB : 0 ≤ B) (ht : τ ∈ Icc 0 1) (θ : ℝ) :
    Budget (lowerJet U n θ) (required J n) h α (2*B) := by
  intro j q hq
  by_cases hj : j < n
  · have hr := allowed hn hj hq
    obtain ⟨hs,hb⟩ := hU j hj
    have hp := project_size hs hb hh false q hr
    rw [add_sub_cancel_right,show weight α j 0 - (q:ℝ) = weight α j q by
      simp [weight]] at hp
    simp only [lowerJet,hj,if_true,norm_neg]
    refine ((project false (U j q)).norm_coe_le_norm _).trans (hp.trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right hB ht.2) (by norm_num)) (by positivity)
  simp only [lowerJet,hj,if_false,norm_zero]
  positivity

#print axioms needed
#print axioms allowed
#print axioms lower_periodic
#print axioms lower_cont
#print axioms Graded.chain
#print axioms Graded.budget
end Helmholtz.P1S5Flow
end
