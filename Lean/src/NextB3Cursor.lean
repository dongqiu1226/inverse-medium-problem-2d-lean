import NextB3Spin

/-! Normalize the derivative of the physical travel time in the
interior variable. It is the negative of the initial velocity of the
reversed connector, normalized in the Euclidean norm. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Adaptive
open Helmholtz.Data Helmholtz.Paper.Stationary Helmholtz.Paper.WKB
open Helmholtz.Concentration.BTwo (grad grad_eval)
open Helmholtz.Interfaces.RayForms (initialSpeed)
open Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.Simple.Upper.Defect (pole pole_norm)
open MeasureTheory Filter Set Metric
open scoped Topology Real ContDiff
set_option maxHeartbeats 2200000

variable {s : Survey} {n : Medium} {R D H t : ℝ} {x : Plane}

def scaleIndex (n : Medium) (x : Plane) := Real.sqrt (n.n x)
def compass (s : Survey) (n : Medium) (x : Plane) := cursor (s.model n) x (scaleIndex n x)
def timeAt (s : Survey) (n : Medium) (x : Plane) := (s.model n).travel x

theorem index_pos (n : Medium) (x : Plane) : 0 < scaleIndex n x :=
  Real.sqrt_pos.mpr (n.pos x)

theorem index_sq (n : Medium) (x : Plane) : scaleIndex n x ^ 2 = n.n x :=
  Real.sq_sqrt (n.pos x).le

structure Inside (s : Survey) (n : Medium) (R : ℝ) (x : Plane) : Prop where
  large : s.b < R
  disk : SmoothDisk n R
  small : ‖x‖ < s.b
  diff : ∀ t, DifferentiableAt ℝ (slab (s.model n) 0 t) x

namespace Inside
variable (h : Inside s n R x)
include h

theorem valid (t : ℝ) : ValidPair n R x (pole s t) :=
  ⟨h.disk.simple,(h.small.trans h.large).le,(pole_norm _ _).le.trans h.large.le⟩

theorem apart (t : ℝ) : x ≠ pole s t := by
  intro he
  exact h.small.ne ((congrArg norm he).trans (pole_norm _ _))

theorem measured (t : ℝ) : timeAt s n x t = distance n x (pole s t) :=
  h.disk.minimum (s.hd.trans s.hb).le h.large (mem_closedBall_zero_iff.mpr h.small.le)
    (mem_closedBall_zero_iff.mpr (pole_norm s t).le)

theorem time_pos (t : ℝ) : 0 < timeAt s n x t :=
  ((h.valid t).positive (h.apart t)).trans_eq (h.measured t).symm

theorem squared (t : ℝ) :
    (fun z => slab (s.model n) 0 t z * slab (s.model n) 0 t z) =ᶠ[𝓝 x]
      energy n (pole s t) := by
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr h.small)] with z hz
  have hv : ValidPair n R z (pole s t) := ⟨h.disk.simple,
    ((mem_ball_zero_iff.mp hz).trans h.large).le,(pole_norm _ _).le.trans h.large.le⟩
  have he : timeAt s n z t = distance n z (pole s t) :=
    h.disk.minimum (s.hd.trans s.hb).le h.large (ball_subset_closedBall hz)
      (mem_closedBall_zero_iff.mpr (pole_norm s t).le)
  simp only [slab,iteratedDeriv_zero,← sq]
  change timeAt s n z t ^ 2 = _
  rw [he,hv.symmetric,distance_sq]

theorem gradient_formula (t : ℝ) :
    grad (slab (s.model n) 0 t) x =
      (-(n.n x)/timeAt s n x t) • velocity n x (pole s t) := by
  apply ext_inner_right ℝ
  intro v
  let f := slab (s.model n) 0 t
  let Y := fun a : ℝ => x+a • v
  have hY : HasDerivAt Y v 0 := by
    simpa only [Y,one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have h₀ : Y 0 = x := by simp [Y]
  have hd := (h.diff t).hasFDerivAt.comp_hasDerivAt_of_eq 0 hY h₀.symm
  have hy := mem_ball_zero_iff.mpr ((pole_norm s t).trans_lt h.large)
  have hx := mem_ball_zero_iff.mpr (h.small.trans h.large)
  have he := ((h.disk.energy_smooth hy hx).differentiableAt (by norm_num)).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 hY h₀.symm
  have ht : Tendsto Y (𝓝 0) (𝓝 x) := by
    have ht := hY.continuousAt.tendsto
    rw [h₀] at ht
    exact ht
  have hp : ((fun z => f z * f z) ∘ Y) =ᶠ[𝓝 0] energy n (pole s t) ∘ Y :=
    (h.squared t).comp_tendsto ht
  have hk := (hd.mul hd).unique (he.congr_of_eventuallyEq hp)
  have h₁ : slab (s.model n) 0 t x = timeAt s n x t := by simp [slab,timeAt]
  simp only [Function.comp_apply,h₀,h₁,h.disk.energy_deriv hy hx] at hk
  have h₂ : velocity n x (pole s t) = -(link n (pole s t) x 1).2 := by
    rw [velocity,(h.valid t).reverse,back,sub_self,neg_neg]
  rw [grad_eval,real_inner_smul_left,h₂,inner_neg_left]
  have hpos := h.time_pos t
  field_simp
  <;> linarith

theorem compass_eq (t : ℝ) :
    compass s n x t = (-scaleIndex n x / timeAt s n x t) • velocity n x (pole s t) := by
  rw [compass,cursor,h.gradient_formula,smul_smul,← index_sq]
  congr 1
  have he := index_pos n x
  have hh := h.time_pos t
  field_simp

theorem unit (t : ℝ) : ‖compass s n x t‖ = 1 := by
  have he : scaleIndex n x * ‖velocity n x (pole s t)‖ = timeAt s n x t :=
    (h.measured t).symm
  rw [h.compass_eq,norm_smul,Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos (index_pos n x),
    abs_of_pos (h.time_pos t),div_mul_eq_mul_div,he,div_self (h.time_pos t).ne']

theorem recover (t : ℝ) :
    (-timeAt s n x t / scaleIndex n x) • compass s n x t = velocity n x (pole s t) := by
  rw [h.compass_eq,smul_smul,show -timeAt s n x t / scaleIndex n x *
    (-scaleIndex n x / timeAt s n x t) = 1 by
      field_simp [(index_pos n x).ne',(h.time_pos t).ne'],one_smul]
end Inside

#print axioms Inside.gradient_formula
#print axioms Inside.recover
end Helmholtz.Simple.Upper.Adaptive
end
