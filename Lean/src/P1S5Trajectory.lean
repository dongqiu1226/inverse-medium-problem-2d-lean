import P1S5Outside
import P1S5SmoothGenerator
import CoFlowLocality

/-!
Class C. Lemma 5.9, source/main.tex 3183–3198.
Flow the actual positive phase of the second medium under the
forward generator. All endpoint derivatives used in the proof
are derivatives of these real angular functions.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.P1S5Cone Helmholtz.Concentration
open Helmholtz.Concentration.MetricPair Real Set
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1450000

def pathState (J : ℕ) (V : ListField) (G : Plane → ℂ) (κ h m s : ℝ)
    (z : Plane) (θ : ℝ) : AngularJet :=
  evolve order (vectorField (datum G κ h m z θ)) s (priorPlus (V h z) J θ)

def path (J : ℕ) (V : ListField) (G : Plane → ℂ) (κ h m s : ℝ) : PhaseJet
  | 0, z, θ => (inner ℝ z (direction θ) : ℂ)
  | i+1, z, θ => pathState J V G κ h m s z θ (i,0)

variable {G : Plane → ℂ} {J n q D : ℕ} {h c κ m B s θ : ℝ} {z : Plane}
    {V : ListField}

theorem prior_full (hv : Built G κ m B J right V)
    (hh : h ∈ Ioc 0 1) (hz : ‖z‖ ≤ 1) : JetChain (priorPlus (V h z) J) (2*J) := by
  intro j r hq t
  by_cases hj : j < J
  · have hs := ((hv h hh z hz).2 j hj).1
    have hr : r+1 ≤ retained J j := by unfold retained; omega
    simp only [priorPlus,hj,if_true]
    exact ((hs r (by omega)).angle (hs (r+1) hr) true) t
  simp only [priorPlus,hj,if_false]
  exact hasDerivAt_const _ _

theorem path_chain (hg : ConeDecay G c D) (hd : 2*(2*J)+3 ≤ D)
    (hv : Built G κ m B J right V) (hh : h ∈ Ioc 0 1) (hz : ‖z‖ ≤ 1) (s : ℝ) :
    JetChain (pathState J V G κ h m s z) (2*J) :=
  evolve_chain (datum_chain hg hd κ m hh hz) (prior_full hv hh hz) s

theorem path_entry (hg : ConeDecay G c D) (hd : 2*(2*J)+3 ≤ D)
    (hv : Built G κ m B J right V) (hh : h ∈ Ioc 0 1) (hz : ‖z‖ ≤ 1)
    (hn : n < J) (hq : q ≤ J+1) (s θ : ℝ) :
    iteratedDeriv q (path J V G κ h m s (n+1) z) θ =
      pathState J V G κ h m s z θ (n,q) := by
  exact congrFun ((path_chain hg hd hv hh hz s).derivative (n:=n) (q:=q) (by omega)) θ

theorem path_initial (J : ℕ) (V : ListField) (G : Plane → ℂ) (κ h m : ℝ)
    (n : ℕ) (hn : n ≤ J) (z : Plane) :
    path J V G κ h m 0 n z = phase V h n z := by
  cases n with
  | zero => rfl
  | succ n =>
    funext t
    simp only [path,pathState,evolve_zero (vector_weight _),priorPlus,
      show n < J by omega,if_true,phase]

theorem path_time (J : ℕ) (V : ListField) (G : Plane → ℂ) (κ h m s : ℝ)
    (z : Plane) (θ : ℝ) (i : Index) :
    HasDerivAt (fun u => pathState J V G κ h m u z θ i)
      (vectorField (datum G κ h m z θ) (pathState J V G κ h m s z θ) i) s :=
  evolve_derivative (vector_weight _) s _ _

theorem path_base (J : ℕ) (V : ListField) (G : Plane → ℂ) (κ h m s : ℝ)
    (z : Plane) :
    deriv (path J V G κ h m s 0 z) = fun t => (intercept z t:ℂ) := by
  have he : path J V G κ h m s 0 z =
      fun t : ℝ => ((z 0*cos t+z 1*sin t : ℝ):ℂ) := by
    funext t
    simp only [path,direction,PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply]
    rfl
  rw [he]
  funext t
  have hu := (((hasDerivAt_cos t).const_mul (z 0)).add
    ((hasDerivAt_sin t).const_mul (z 1))).ofReal_comp.deriv
  simp only [Pi.add_apply] at hu
  rw [hu,intercept]
  push_cast
  ring

#print axioms prior_full
#print axioms path_chain
#print axioms path_entry
#print axioms path_initial
#print axioms path_time
#print axioms path_base
end Helmholtz.P1S5Flow
end
