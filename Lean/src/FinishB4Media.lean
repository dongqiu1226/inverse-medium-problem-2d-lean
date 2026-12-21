import FinishB4Compression

/-! Preservation of positivity and of the two different support radii.
For upper bounds the coefficient must equal one including the unit circle.
For lower bounds the contrast support is closed and lies in the half disk. -/
noncomputable section
namespace Helmholtz.Simple.Diff.Smoothing
open Helmholtz.Data Helmholtz.Concentration.Virial
open Helmholtz.P1S5Flow (smallClass)
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
set_option maxHeartbeats 2200000

variable {w : Plane → ℝ} {r β ε : ℝ} {l : ℕ} {n m : Medium}

theorem Kernel.average_sub (h : Kernel w r) (n : Medium) (x : Plane) :
    raw w (fun z => n.n z - 1) r x = smoothValue w n.n ((1+r) • x) - 1 :=
  (h.support.sub_const (shift n.cont ((1+r) • x)) 1).symm

theorem Kernel.positive_average (h : Kernel w r) (n : Medium) (x : Plane) :
    0 < smoothValue w n.n x := by
  have hn : (closedBall (0:Plane) (r/2)).Nonempty :=
    ⟨0,mem_closedBall_self (half_pos h.pos).le⟩
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall (0:Plane) (r/2)).exists_isMinOn hn
    (shift n.cont x).continuousOn
  have hi := h.support.le (show Continuous (fun _ : Plane => n.n (x-z)) from continuous_const)
    (shift n.cont x) (fun y hy => hz (mem_closedBall_zero_iff.mpr hy))
  rw [h.support.constant] at hi
  exact (n.pos _).trans_le hi

theorem Kernel.positive (h : Kernel w r) (n : Medium) (l : ℕ) (x : Plane) :
    0 < adjusted w n l r x := by
  have hp := h.pos
  have ht : 0 < factor l r := by unfold factor; positivity
  have hb := mul_pos ht (h.positive_average n ((1+r) • x))
  rw [adjusted,scale,h.average_sub,smul_eq_mul]
  nlinarith only [hb,factor_le_one l hp]

theorem Kernel.exterior (h : Kernel w r) (n : Medium) (l : ℕ)
    (x : Plane) (hx : 1 ≤ ‖x‖) : adjusted w n l r x = 1 := by
  have hp := h.pos
  have hd : flatOutside n.n 1 := fun y hy => n.exterior _ hy.le
  have hy : 1 + r/2 < ‖(1+r) • x‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    linarith [le_mul_of_one_le_right (by positivity : 0 ≤ 1+r) hx]
  rw [adjusted,scale,h.average_sub,smoothed_support h.support hd _ hy,sub_self,smul_zero,add_zero]

theorem Kernel.half (h : Kernel w r) (n : Medium) (l : ℕ)
    (hn : tsupport (fun y => n.n y - 1) ⊆ closedBall 0 (1/2)) :
    tsupport (fun y => adjusted w n l r y - 1) ⊆ closedBall 0 (1/2) := by
  have hd : flatOutside n.n (1/2) := by
    intro y hy
    by_contra he
    have hx := hn (subset_closure (show y ∈ Function.support (fun z => n.n z - 1)
      from sub_ne_zero.mpr he))
    exact hy.not_ge (mem_closedBall_zero_iff.mp hx)
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  apply mem_closedBall_zero_iff.mpr
  by_contra! hgt
  have hp := h.pos
  have hy : 1/2 + r/2 < ‖(1+r) • x‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    linarith [mul_lt_mul_of_pos_left hgt (by positivity : 0 < 1+r)]
  apply hx
  change adjusted w n l r x - 1 = 0
  rw [adjusted,scale,h.average_sub,smoothed_support h.support hd _ hy,sub_self,
    smul_zero,add_zero,sub_self]

theorem Kernel.medium (h : Kernel w r) (n : Medium) (l : ℕ) :
    ∃ m : Medium, m.n = adjusted w n l r :=
  realize_medium (h.smooth_adjusted n l).continuous (h.positive n l) (h.exterior n l)

theorem Kernel.small (h : Kernel w r) (hn : n ∈ smallClass l β ε)
    (hv : β ≤ 1) (hm : m.n = adjusted w n l r) : m ∈ smallClass l β ε :=
  ⟨by rw [hm]; exact h.half n l hn.1,h.regular (small_regular hn) hv hm⟩

#print axioms Kernel.medium
#print axioms Kernel.small
end Helmholtz.Simple.Diff.Smoothing
end
