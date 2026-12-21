import P1S5Phase

/-!
Class C. Lemma 5.9, source/main.tex 3131–3157, 3197–3206.
An exterior identity on values alone suffices. We differentiate this
identity through the flow with the already constructed positive jet.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.P1S5Cone Helmholtz.Concentration
open Helmholtz.Concentration.MetricPair Real Set
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1350000

def priorPlus (U : Prefix) (n : ℕ) (θ : ℝ) : AngularJet :=
  fun i => if i.1 < n then asReal (project true (U i.1 i.2)) θ else 0

def transport (z : Plane) : Family :=
  if z 0 < 0 then fun a => action a else fun a => (action (barData a)).symm

def OutsideLaw (G : Plane → ℂ) (κ m c : ℝ) (J : ℕ) (U V : ListField) :=
  ∀ h ∈ Ioc 0 1, ∀ z : Plane, ‖z‖ = 1/3 → c < |z 0| → ∀ n < J, ∀ θ,
    phase U h (n+1) z θ - phase V h (n+1) z θ =
      diff (transport z) (datum G κ h m z θ) (priorPlus (V h z) n θ) (n,0)

variable {G : Plane → ℂ} {J n q D : ℕ} {h c κ m B C α τ : ℝ} {z : Plane}
    {F : Family} {U V : ListField}

theorem transport_chain (z : Plane) : Preserves (transport z) := by
  unfold transport
  split
  · exact action_preserves
  exact inverse_preserves.bar

theorem transport_bound (z : Plane) (D : ℕ) {A : ℝ} (ha : 0 ≤ A) :
    Moves D A (transport z) (moveCost D A) := by
  unfold transport
  split
  · exact forward _ ha
  exact (backward _ ha).bar

theorem prior_chain {u : Prefix} (hu : Graded u J J h α B τ) (hn : n < J) :
    JetChain (priorPlus u n) (required J n) := by
  intro j q hq θ
  by_cases hj : j < n
  · have hr := allowed hn hj (q:=q+1) (by omega)
    have hs := (hu j (hj.trans hn)).1
    simp only [priorPlus,hj,if_true]
    exact ((hs q (by omega)).angle (hs (q+1) hr) true) θ
  simp only [priorPlus,hj,if_false]
  exact hasDerivAt_const _ _

theorem prior_budget {u : Prefix} (hu : Graded u J J h α B τ) (hn : n < J)
    (hh : 0 < h) (hB : 0 ≤ B) (ht : τ ∈ Icc 0 1) (θ : ℝ) :
    Budget (priorPlus u n θ) (required J n) h α (2*B) := by
  intro j q hq
  by_cases hj : j < n
  · have hr := allowed hn hj hq
    obtain ⟨hs,hb⟩ := hu j (hj.trans hn)
    have hp := project_size hs hb hh true q hr
    rw [add_sub_cancel_right,show weight α j 0 - (q:ℝ) = weight α j q by
      simp [weight]] at hp
    simp only [priorPlus,hj,if_true]
    refine ((project true (u j q)).norm_coe_le_norm _).trans (hp.trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right hB ht.2) (by norm_num)) (by positivity)
  simp only [priorPlus,hj,if_false,norm_zero]
  positivity

theorem JetChain.derivative {x : ℝ → AngularJet} (hx : JetChain x D) (hn : n+q ≤ D) :
    iteratedDeriv q (fun θ => x θ (n,0)) = fun θ => x θ (n,q) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [iteratedDeriv_succ,ih (by omega)]
    funext θ
    exact (hx n q (by omega) θ).deriv

theorem outside_derivative (hG : ConeDecay G c D) (hd : 2*(3*J)+J+4 ≤ D)
    (hu : Built G κ m B J left U) (hv : Built G κ m C J right V)
    (ho : OutsideLaw G κ m c J U V) (hh : h ∈ Ioc 0 1)
    (hz : ‖z‖ = 1/3) (hc : c < |z 0|) (hn : n < J) (hq : q ≤ J+1) (θ : ℝ) :
    iteratedDeriv q (phase U h (n+1) z) θ - iteratedDeriv q (phase V h (n+1) z) θ =
      diff (transport z) (datum G κ h m z θ) (priorPlus (V h z) n θ) (n,q) := by
  have hz' : ‖z‖ ≤ 1 := by linarith
  have hp := prior_chain (hv h hh z hz').2 hn
  have ha := datum_chain hG (by have := needed hn; omega : 2*required J n+3 ≤ D)
    κ m hh hz'
  have hx := (transport_chain z ha hp).sub hp
  have he := funext (ho h hh z hz hc n hn)
  have hsub := (enlarge hh.1 (le_max_left _ (C*gain J h z)) (hu.correct hh hz' hn)).sub_jet
    (enlarge hh.1 (le_max_right _ _) (hv.correct hh hz' hn)) hq
  have ht := hx.derivative (by unfold required retained; omega : n+q ≤ required J n)
  rw [← Pi.sub_apply,← hsub,he]
  exact congrFun ht θ

#print axioms transport_chain
#print axioms transport_bound
#print axioms prior_chain
#print axioms prior_budget
#print axioms JetChain.derivative
#print axioms outside_derivative
end Helmholtz.P1S5Flow
end
