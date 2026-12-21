import WaVolume

/-! Lemma 2.2. The same canonical cut gives the one-sided physical
resolvent interface used in Sections 3 and 4 on every smaller pair of disks. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate RealInnerProductSpace
namespace Helmholtz.WaveWindow.Control

open Helmholtz.Direct.Cut (Resolvent Synthesis ResolventBound SynthesisBound)
open Helmholtz.Paper.SmoothRows (rawForced cutResolvent agreesOn)
open Helmholtz.Concentration Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding.Coarse Helmholtz.Concentration.Virial
open Helmholtz.Concentration.LocalResolvent (radiates)
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball onBall ball_ae)
open Helmholtz.Direct.Comparison (Field diskNorm disk_extension WeakPartial)
variable {n m : Coef} {u F : Field} {k S : ℝ} {R G A : Resolvent}

theorem cut_from_canonical (hd : DiskUnique) (hR : Canonical R n k S)
    {a : ℝ} (ha : 0 < a) (hn : Eligible a n) (hk : 0 < k)
    (hS : 3/2 < S) {r L : ℝ} (hr : r < S) (hL : L < S) :
    cutResolvent R n k r L := by
  intro u F f hu hc he hw ho
  have hs : tsupport F ⊆ Metric.closedBall (0:Node) S :=
    hc.trans (Metric.closedBall_subset_closedBall hr.le)
  have hf := (Lp.memLp f).ae_eq he
  have hg : OutgoingDisk n u F k S :=
    ⟨hk,hS,hn.1,fun x ↦ ha.trans_le (hn.2.1 x),hn.2.2,hu,hf,hs,hw,ho⟩
  have hx : ∀ᵐ x : Node, F x = (ball S).indicator (fun y ↦ f y) x := by
    filter_upwards [he] with x h
    by_cases ht : x ∈ ball S
    · rw [indicator_of_mem ht,h]
    rw [indicator_of_notMem ht]
    by_contra hm
    have hz : x ∈ tsupport F := subset_closure (show x ∈ Function.support F from hm)
    have hi := Metric.mem_closedBall.mp (hc hz)
    rw [dist_zero_right] at hi
    exact ht (mem_ball.mpr (hi.trans_lt hr))
  have hi := same_solution hd hR hg hx
  filter_upwards [hi] with x h hxl
  exact h.trans (indicator_of_mem (mem_ball.mpr (hxl.trans_lt hL)) _)

theorem left_inverse {R G B : Resolvent} (h : R = G + R*B*G) :
    (1+R*B)*(1-G*B) = 1 := by
  have hu := congrArg (fun W : Resolvent ↦ W*B) h
  change R*B = (G+R*B*G)*B at hu
  rw [add_mul] at hu
  calc
    _ = 1+(R*B-(G*B+R*B*G*B)) := by noncomm_ring
    _ = 1 := by rw [← hu,sub_self,add_zero]

theorem perturb_equation {R G T T₀ J : Resolvent}
    (hi : J*(1-T₀) = 1) (hr : R = G+T*R) :
    R = J*G + J*(T-T₀)*R := by
  have he : (1-T₀)*R = G+(T-T₀)*R := by
    rw [sub_mul,one_mul,sub_mul,← add_sub_assoc]
    exact congrArg (fun x ↦ x-T₀*R) hr
  calc
    R = (J*(1-T₀))*R := by rw [hi,one_mul]
    _ = _ := by rw [mul_assoc,he,mul_add,← mul_assoc]

#print axioms cut_from_canonical
#print axioms left_inverse
#print axioms perturb_equation
end Helmholtz.WaveWindow.Control
end
