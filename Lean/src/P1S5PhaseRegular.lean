import P1S5SymbolPhase
import Helmholtz.P1S5JointSmooth

/-!
Class C. Lemma 5.9, source/main.tex 3082–3112.
Joint regularity of every actual correction phase. We construct a
slightly longer recursive list so the final retained coefficient
also carries the number of derivatives needed by B.2.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.Concentration Real Filter Set
open scoped Topology ComplexConjugate
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1650000
open Helmholtz.Concentration.MetricPair
open Helmholtz.P1S5Cone

variable {G : Plane → ℂ} {κ h m B c b : ℝ} {J n q D N : ℕ} {F : Family}
    {U : ListField} {z : Plane} {A : Set Plane}

theorem Built.phase_tower (hu : Built G κ m B J F U) (hf : SymMap F)
    (hg : ConeDecay G c D) (hd : 2*(3*J+N+2)+J+4 ≤ D)
    (hn : n < J) (hr : N+1 ≤ retained J n) :
    Tower univ N (weight (m-5/2) n 0) (fun q => signEntry U n q true) := by
  constructor
  · intro q hq
    have he := hu.sign_symbol hf hg hd (A:=univ) (b:=0) (.inl rfl)
      hn (hq.trans hr) true
    simpa [weight] using he
  intro q hq h hh z hz t
  have hs := ((hu h hh z hz.le).2 n hn).1
  exact (hs q (by omega)).angle (hs (q+1) (by omega)) true t

theorem initial_joint (p : JointPoint) (N : ℕ) :
    ContDiffAt ℝ N (fun v : JointPoint => (inner ℝ v.1 (direction v.2):ℂ)) p := by
  have ht : ContDiffAt ℝ N (fun v : JointPoint => v.1 0*cos v.2 + v.1 1*sin v.2) p := by
    fun_prop
  simp only [direction,PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply]
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp p ht

theorem Built.phase_smooth (hu : Built G κ m B J F U) (hf : SymMap F)
    (hg : ConeDecay G c D) (hd : 2*(3*J+N+2)+J+4 ≤ D)
    (hn : n ≤ J) (hr : N ≤ J) (hh : h ∈ Ioc 0 1) :
    ContDiffOn ℝ N (fun p : JointPoint => phase U h n p.1 p.2)
      (Metric.ball (0 : Plane) (1/2) ×ˢ univ) := by
  intro p hp
  have hz : ‖p.1‖ < 1 := lt_trans (mem_ball_zero_iff.mp hp.1) (by norm_num)
  cases n with
  | zero => exact (initial_joint p N).contDiffWithinAt
  | succ n =>
    have ht := hu.phase_tower hf hg hd (n:=n) (by omega) (by unfold retained;omega)
    exact (ht.smooth hh hz p.2).contDiffWithinAt

#print axioms Built.phase_tower
#print axioms initial_joint
#print axioms Built.phase_smooth
end Helmholtz.P1S5Flow
end
