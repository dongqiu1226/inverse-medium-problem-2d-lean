import Helmholtz.P1S6Mass

/-! Section 6. Half-turn commutation with the full strip PDE, before taking any moments. -/
noncomputable section
open scoped ContDiff Real
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

variable {u w : ℝ × ℝ → ℂ}

def turn (w : ℝ × ℝ → ℂ) := flipY (travel π w)
def combine (c : ℂ) (u w : ℝ × ℝ → ℂ) (z : ℝ × ℝ) := u z - c*w z

theorem Patch.turn_patch (hw : Patch w) : Patch (turn w) :=
  (hw.travel_patch π).flip_patch

theorem Patch.combine_patch (hu : Patch u) (hw : Patch w) (c : ℂ) :
    Patch (combine c u w) :=
  ⟨hu.smooth.sub (contDiff_const.mul hw.smooth),hu.compact.sub hw.compact.mul_left⟩

theorem Patch.combine_dx (hu : Patch u) (hw : Patch w) (c : ℂ) :
    dx (combine c u w) = combine c (dx u) (dx w) := by
  funext z
  have h := (((hu.lineX z.2).smooth.differentiable (by simp) z.1).hasDerivAt.sub
    (((hw.lineX z.2).smooth.differentiable (by simp) z.1).hasDerivAt.const_mul c)).deriv
  rw [hu.derivX, hw.derivX] at h
  exact (congrFun ((hu.combine_patch hw c).derivX z.2) z.1).symm.trans h

theorem Patch.combine_dy (hu : Patch u) (hw : Patch w) (c : ℂ) :
    dy (combine c u w) = combine c (dy u) (dy w) := by
  funext z
  have h := (((hu.lineY z.1).smooth.differentiable (by simp) z.2).hasDerivAt.sub
    (((hw.lineY z.1).smooth.differentiable (by simp) z.2).hasDerivAt.const_mul c)).deriv
  rw [hu.derivY, hw.derivY] at h
  exact (congrFun ((hu.combine_patch hw c).derivY z.1) z.2).symm.trans h

theorem Patch.turn_dx (hw : Patch w) : dx (turn w) = turn (dx w) := by
  funext z
  have h := (shift_deriv (hw.lineX (-z.2)).smooth π z.1).deriv
  rw [hw.derivX] at h
  simp only [add_comm π] at h
  exact (congrFun (hw.turn_patch.derivX z.2) z.1).symm.trans h

theorem Patch.turn_dy (hw : Patch w) : dy (turn w) = fun z => -turn (dy w) z := by
  funext z
  have h := (((hw.lineY (z.1+π)).smooth.differentiable (by simp) (-z.2)).hasDerivAt.scomp
    z.2 (hasDerivAt_id' z.2).neg).deriv
  rw [hw.derivY,neg_one_smul] at h
  exact (congrFun (hw.turn_patch.derivY z.1) z.2).symm.trans h

theorem Patch.turn_dyy (hw : Patch w) : dy (dy (turn w)) = turn (dy (dy w)) := by
  funext z
  refine (congrFun (hw.turn_patch.py.derivY z.1) z.2).symm.trans ?_
  rw [hw.turn_dy,deriv.fun_neg,hw.py.turn_patch.derivY,hw.py.turn_dy]
  simp

theorem Patch.helm_delta (hw : Patch w) (q : ℝ) :
    helm q (delta q w) = delta q (helm q w) := by
  change helm q (combine (phase q) (turn w) w) = _
  rw [(hw.turn_patch.combine_patch hw (phase q)).helm_eq,
    hw.turn_patch.combine_dx hw,hw.turn_patch.px.combine_dx hw.px,
    hw.turn_patch.combine_dy hw,hw.turn_patch.py.combine_dy hw.py,
    hw.turn_dx,hw.px.turn_dx,hw.turn_dyy,hw.helm_eq]
  funext z
  simp only [combine,turn,delta,flipY,travel,index,Real.cosh_neg]
  ring

#print axioms Patch.turn_patch
#print axioms Patch.combine_patch
#print axioms Patch.combine_dx
#print axioms Patch.combine_dy
#print axioms Patch.turn_dx
#print axioms Patch.turn_dy
#print axioms Patch.turn_dyy
#print axioms Patch.helm_delta
end Helmholtz.Instability.P1Strip
