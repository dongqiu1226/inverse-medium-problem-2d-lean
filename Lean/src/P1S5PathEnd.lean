import P1S5Trajectory
import P1S5SignLaw

/-!
Class C. Lemma 5.9, source/main.tex 3183–3198.
Only endpoint jets at the selected angle are compared. No radius
of the neighborhood of agreement enters any constant.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.P1S5Cone Helmholtz.Concentration
open Helmholtz.Concentration.MetricPair Real Set
set_option maxHeartbeats 1600000

variable {G : Plane → ℂ} {J n q D : ℕ} {h c κ m B C s θ : ℝ} {z z' : Plane}
    {U V : ListField}

theorem base_contDiff (z : Plane) (q : ℕ) (θ : ℝ) :
    ContDiffAt ℝ q (fun u => (inner ℝ z (direction u) : ℂ)) θ := by
  have ht : ContDiffAt ℝ q (fun t : ℝ => z 0*cos t + z 1*sin t) θ := by fun_prop
  simp only [direction,PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply]
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp θ ht

theorem path_table (hg : ConeDecay G c D) (hd : 2*(2*J)+3 ≤ D)
    (hv : Built G κ m B J right V) (hh : h ∈ Ioc 0 1) (hz : ‖z‖ ≤ 1) (hz' : ‖z'‖ ≤ 1)
    (s θ : ℝ) (i : ℕ) (hi : i ≤ J) (q : ℕ) (hq : q ≤ J+1) :
    P1Flow.table (path J V G κ h m s) z z' θ i q =
    iteratedDeriv q (path J V G κ h m s i z') θ -
      iteratedDeriv q (path J V G κ h m s i z) θ := by
  cases i with
  | zero => exact iteratedDeriv_fun_sub (base_contDiff z' q θ) (base_contDiff z q θ)
  | succ i =>
    have hx := path_chain hg hd hv hh hz s
    have hy := path_chain hg hd hv hh hz' s
    have hk : i+q ≤ 2*J := by omega
    have h₁ := congrFun ((hy.sub hx).derivative hk) θ
    rw [path_entry hg hd hv hh hz' (by omega : i < J) hq,
      path_entry hg hd hv hh hz (by omega : i < J) hq]
    exact h₁

theorem path_end (hg : ConeDecay G c D) (hd : 2*(3*J)+J+4 ≤ D)
    (hc : 0 < c) (hu : Built G κ m B J left U) (hv : Built G κ m C J right V)
    (hh : h ∈ Ioc 0 1) (hz : ‖z‖ = 1/3) (he : c < |z 0|)
    (ha : let a := datum G κ h m z θ; action a = (action (barData a)).symm)
    (hn : n < J) (hq : q ≤ J+1) :
    iteratedDeriv q (path J V G κ h m 1 (n+1) z) θ =
    iteratedDeriv q (phase U h (n+1) z) θ := by
  have hz' : ‖z‖ ≤ 1 := by linarith
  let a := datum G κ h m z θ
  have ht : transport z a = action a := by
    unfold transport
    split
    · rfl
    exact Eq.symm (congrArg (fun u : Equiv.Perm AngularJet => u.toFun) ha)
  have ho := outside_derivative hg hd hu hv (cone_outside hg hc hd hu hv) hh hz he hn hq θ
  have hp : Agree n q (priorPlus (V h z) n θ) (priorPlus (V h z) J θ) := by
    intro i hi r _
    simp only [priorPlus,hi,hi.trans hn,if_true]
  rw [transport_local z a hp] at ho
  have hi : priorPlus (V h z) J θ (n,q) = iteratedDeriv q (phase V h (n+1) z) θ := by
    rw [hv.positive_derivative hh hz' hn (by unfold retained; omega : q ≤ retained J n)]
    simp only [priorPlus,hn,if_true]
  unfold diff at ho
  rw [ht,hi] at ho
  rw [path_entry hg (by omega : 2*(2*J)+3 ≤ D) hv hh hz' hn hq]
  exact (sub_left_inj.mp ho).symm

#print axioms base_contDiff
#print axioms path_table
#print axioms path_end
end Helmholtz.P1S5Flow
end
