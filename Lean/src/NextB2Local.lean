import NextB2Identity
import NextB2Weighted
import P1S5Normal

/-! Reuse of the polar expansion on the entire intermediate disk.
A second copy of the cutoff is included in the backprojection so
that both multiplication factors in the remainder are compact. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Kernel
open Helmholtz.P1S5Polar (Coeffs coords radius disk Estimates)
open Helmholtz.P1S5Symbol (fourth Symbol)
open MeasureTheory Filter Metric Set
open scoped Real
set_option maxHeartbeats 2100000

variable {s : Survey} {a : Medium} {g : Coeffs} {c R B C : ℝ}

def radiusMid (s : Survey) := (1+s.D)/2
theorem mid_gt (s : Survey) : 1 < radiusMid s := by unfold radiusMid;linarith [s.hd]
theorem mid_lt (s : Survey) : radiusMid s < s.D := by unfold radiusMid;linarith [s.hd]

def cut (s : Survey) (x : Plane) := disk (mid_gt s) x
theorem cut_one {x : Plane} (hx : ‖x‖ ≤ 1) : cut s x = 1 :=
  (disk (mid_gt s)).one_of_mem_closedBall (by simpa [disk,mem_closedBall] using hx)
theorem cut_zero {x : Plane} (hx : radiusMid s ≤ ‖x‖) : cut s x = 0 :=
  (disk (mid_gt s)).zero_of_le_dist (by simpa [disk] using hx)
theorem cut_nonneg (s : Survey) (x : Plane) : 0 ≤ cut s x := (disk (mid_gt s)).nonneg
theorem cut_le (s : Survey) (x : Plane) : cut s x ≤ 1 := (disk (mid_gt s)).le_one
theorem cut_smooth (s : Survey) : ContDiff ℝ 4 (cut s) := (disk (mid_gt s)).contDiff
theorem cut_support (s : Survey) : tsupport (cut s) ⊆ closedBall (0:Plane) (radiusMid s) := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun h => hx (cut_zero h.le)

def residual (s : Survey) (a : Medium) (x y : Plane) :=
  cut s x * cut s y * RayForms.residual a (s.j a) x y

def matrix (s : Survey) (g : Coeffs) : P1S5Kernel.Matrix :=
  Function.curry (P1S5Polar.kernel (g.localized (mid_gt s)))

theorem matrix_eq (hR : s.D ≤ R) (hc : 0 < c) (hg : g.OnDisk R c B)
    (he : FullIdentityE s a g) (x y : Plane) (hxy : x ≠ y) :
    matrix s g x y = residual s a x y := by
  change radius (x,y)*g.localized (mid_gt s) (coords (x,y)) = _
  rw [P1S5Polar.Coeffs.localized,P1S5Polar.window,
    P1S5Polar.endpoint_coords (x,y) hxy]
  change radius (x,y)*(cut s x*cut s y*g.reduced (coords (x,y))) = _
  rw [residual,mul_left_comm]
  by_cases hx : ‖x‖ < radiusMid s
  · by_cases hy : ‖y‖ < radiusMid s
    · have hx' := hx.trans (mid_lt s)
      have hy' := hy.trans (mid_lt s)
      have ht := hg (x,y) hxy (hx'.le.trans hR) (hy'.le.trans hR)
      have hm := Coeffs.cancel ht hc (P1S5Polar.radius_pos (p:=(x,y)) hxy).ne'
      obtain ⟨hj,hw⟩ := he x (mem_ball_zero_iff.mpr hx') y (mem_ball_zero_iff.mpr hy') hxy
      rw [RayForms.residual,RayForms.normal,RayForms.principal,hj,
        mul_assoc 2 _ (fourth a y)⁻¹,hw,norm_sub_rev]
      exact congrArg (fun u => cut s x*cut s y*u) hm.symm
    simp [cut_zero (le_of_not_gt hy)]
  simp [cut_zero (le_of_not_gt hx)]

structure SmoothKernel (s : Survey) (g : Coeffs) (C : ℝ) : Prop where
  regular : Regular C (2*radiusMid s) (matrix s g)
  estimates : Estimates C (Function.uncurry (matrix s g))

theorem uniform_kernel (s : Survey) (hR : s.D ≤ R) (hc : 0 < c) (B : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ g : Coeffs, g.OnDisk R c B → SmoothKernel s g C := by
  obtain ⟨P,hp⟩ := P1S5Polar.expansion_profile (mid_gt s) hc B
  obtain ⟨C,hC,h⟩ := P1S5Polar.profile_estimates P (2*radiusMid s)
  refine ⟨C,hC,?_⟩
  intro g hg
  have hl := (mid_lt s).le.trans hR
  have hm := hp g fun p hxy hx hy => hg p hxy (hx.trans hl) (hy.trans hl)
  exact ⟨(h _ hm).regular hC hm (by linarith [mid_gt s]),h _ hm⟩

def omega (a : Medium) (x : Plane) := (fourth a x)⁻¹
def sigma (s : Survey) (a : Medium) (x : Plane) : ℂ := ((cut s x*omega a x : ℝ):ℂ)
def reciprocal (s : Survey) (a : Medium) (x : Plane) : ℂ :=
  ((cut s x^2*fourth a x : ℝ):ℂ)
def outer (s : Survey) (a : Medium) (x : Plane) := cut s x*(fourth a x)^2/(4*π)
def outerC (s : Survey) (a : Medium) (x : Plane) := (outer s a x:ℂ)
def weightOut (s : Survey) (a : Medium) (x : Plane) := cut s x*outer s a x

theorem fourth_positive (a : Medium) (x : Plane) : 0 < fourth a x :=
  Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (a.pos _))

theorem principal_factor (s : Survey) (a : Medium) (x : Plane) :
    ((weightOut s a x * (2*omega a x):ℝ):ℂ) = reciprocal s a x*((2*π:ℝ):ℂ)⁻¹ := by
  have hp := fourth_positive a x
  rw [reciprocal,← Complex.ofReal_inv,← Complex.ofReal_mul]
  congr 1
  unfold weightOut outer omega
  field_simp <;> ring

end Helmholtz.Simple.Upper.HalfOrder
end
