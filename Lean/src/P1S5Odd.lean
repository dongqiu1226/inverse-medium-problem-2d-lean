import Helmholtz.P1S5SplitWave
import P1S5OddAction
import P1S5LocalNewton
import P1S5Phase

/-!
Class C. Lemma 5.9, source/main.tex 3050–3064.
The missing zeroth mode vanishes at every step. The projected phases
therefore solve the actual split equation, in every retained derivative.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.P1S5Cone Helmholtz.Concentration
open Helmholtz.Concentration.MetricPair Real Set
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1350000

def jet (Φ : PhaseJet) (z : Plane) (θ : ℝ) : AngularJet :=
  fun i => iteratedDeriv i.2 (Φ (i.1+1) z) θ

variable {G : Plane → ℂ} {J n q : ℕ} {h κ m B : ℝ} {z : Plane}
    {F : Family} {U : ListField}

theorem Built.odd_base (hu : Built G κ m B J F U) (hf : Equivariant F) (hl : Local F)
    (hh : h ∈ Ioc 0 1) (hz : ‖z‖ ≤ 1) (hn : n < J) :
    P1S5Angular.Odd (U h z n 0) := by
  obtain ⟨he,hb⟩ := hu h hh z hz
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro θ
    have hy : Agree n 0 (lowerJet (U h z) n (θ+π)) (-lowerJet (U h z) n θ) := by
      intro j hj r hr
      have hj' := hj.trans hn
      have hq := allowed hn hj (q:=r) (by unfold required; omega)
      have hs := (hb j hj').1
      have ho := hs.odd (ih j hj hj') r (by omega)
      have hp := ho.projected (hs r hq) false θ
      simp only [lowerJet,hj,if_true,Pi.neg_apply,hp]
    rw [he n hn 0 (by omega),he n hn 0 (by omega),turn_data,hl _ hy]
    unfold diff
    rw [hf,Pi.neg_apply,Pi.neg_apply]
    ring

theorem Built.odd (hu : Built G κ m B J F U) (hf : Equivariant F) (hl : Local F)
    (hh : h ∈ Ioc 0 1) (hz : ‖z‖ ≤ 1) (hn : n < J) (hq : q ≤ retained J n+1) :
    P1S5Angular.Odd (U h z n q) :=
  ((hu h hh z hz).2 n hn).1.odd (hu.odd_base hf hl hh hz hn) q hq

theorem Built.lower_agree (hu : Built G κ m B J F U) (hh : h ∈ Ioc 0 1)
    (hz : ‖z‖ ≤ 1) (hn : n < J) (hq : q ≤ retained J n+1) (θ : ℝ) :
    Agree n q (jet (negative U h) z θ) (lowerJet (U h z) n θ) := by
  intro j hj r hr
  have hu' := allowed hn hj (q:=r) (by unfold required; omega)
  simp only [jet,lowerJet,hj,if_true,hu.negative_derivative hh hz (hj.trans hn) hu']

theorem Built.split (hu : Built G κ m B J F U) (hf : Equivariant F) (hl : Local F)
    (hh : h ∈ Ioc 0 1) (hz : ‖z‖ ≤ 1) (hn : n < J) (hq : q ≤ retained J n) (θ : ℝ) :
    F (datum G κ h m z θ) (jet (negative U h) z θ) (n,q) =
      jet (phase U h) z θ (n,q) := by
  have hs := ((hu h hh z hz).2 n hn).1
  have ho := hu.odd hf hl hh hz hn (by omega : q ≤ retained J n+1)
  have hp := congrArg (fun w : Wave => asReal w θ) (ho.split (hs q hq))
  change asReal (project true (U h z n q)) θ - (-asReal (project false (U h z n q)) θ) =
    asReal (U h z n q) θ at hp
  rw [(hu h hh z hz).1 n hn q (by omega) θ,
    ← hl _ (hu.lower_agree hh hz hn (by omega : q ≤ retained J n+1) θ)] at hp
  unfold diff at hp
  have he : jet (phase U h) z θ (n,q) - jet (negative U h) z θ (n,q) =
      F (datum G κ h m z θ) (jet (negative U h) z θ) (n,q) - jet (negative U h) z θ (n,q) := by
    simpa only [jet,hu.positive_derivative hh hz hn hq,hu.negative_derivative hh hz hn hq] using hp
  linear_combination -he

#print axioms Built.odd_base
#print axioms Built.odd
#print axioms Built.lower_agree
#print axioms Built.split
end Helmholtz.P1S5Flow
end
