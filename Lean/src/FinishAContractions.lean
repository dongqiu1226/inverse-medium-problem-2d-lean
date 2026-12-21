import FinishACoefficients

/-! First-order terms of the ordered product. The adjoint acts on
the first amplitude only. Its mixed trace contributes with the same
sign as the first composition term in left quantization. -/
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open scoped ContDiff InnerProduct
namespace Helmholtz.StaticConstruction.Standard.Fixed

variable {a b : Pair → ℝ}

def dir (v : Pair) (f : Pair → ℝ) (z : Pair) := fderiv ℝ f z v

theorem dir_smooth (ha : ContDiff ℝ ∞ a) (v : Pair) :
    ContDiff ℝ ∞ (dir v a) := (contDiff_infty_iff_fderiv.mp ha).2.clm_apply contDiff_const

theorem dir_mul (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (v : Pair) :
    dir v (a*b) = a * dir v b + b * dir v a := by
  funext z
  have he := (((contDiff_infty_iff_fderiv.mp ha).1 z).hasFDerivAt.mul
    ((contDiff_infty_iff_fderiv.mp hb).1 z).hasFDerivAt).fderiv
  simpa only [dir,Pi.mul_def,Pi.add_def,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul] using DFunLike.congr_fun he v

theorem dir_add (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (v : Pair) :
    dir v (a+b) = dir v a + dir v b := by
  funext z
  have he := (((contDiff_infty_iff_fderiv.mp ha).1 z).hasFDerivAt.add
    ((contDiff_infty_iff_fderiv.mp hb).1 z).hasFDerivAt).fderiv
  exact DFunLike.congr_fun he v

theorem dir_cross (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (u v : Pair) :
    dir u (dir v (a*b)) =
      a*dir u (dir v b) + dir v b * dir u a +
      (b*dir u (dir v a) + dir v a * dir u b) := by
  rw [dir_mul ha hb v,dir_add (a := a * dir v b) (b := b * dir v a) (ha.mul (dir_smooth hb v)) (hb.mul (dir_smooth ha v)),
    dir_mul ha (dir_smooth hb v),dir_mul hb (dir_smooth ha v)]

def axis (i : Fin 2) : Plane := EuclideanSpace.single i 1

theorem components (ha : ContDiff ℝ ∞ a) (z : Pair) (i : Fin 2) :
    dx a z i = dir (axis i,0) a z ∧ dp a z i = dir (0,axis i) a z := by
  have step (x : Plane) : HasDerivAt (fun t : ℝ => x+t • axis i) (axis i) 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const (axis i)).const_add x
  have hf := ha.differentiable (by simp)
  constructor
  · have h := (step z.1).prodMk (hasDerivAt_const (0:ℝ) z.2)
    simpa only [dir,Function.comp_def,zero_smul,add_zero] using!
      ((hf _).hasFDerivAt.comp_hasDerivAt 0 h).deriv
  have h := (hasDerivAt_const (0:ℝ) z.1).prodMk (step z.2)
  simpa only [dir,Function.comp_def,zero_smul,add_zero] using!
    ((hf _).hasFDerivAt.comp_hasDerivAt 0 h).deriv

theorem trace_const (a : Pair → ℝ) (c : ℝ) : mixedTrace (residue c a) = mixedTrace a := by
  funext z
  unfold mixedTrace residue
  simp only [fderiv_sub_const]

theorem trace_mul (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (z : Pair) :
    mixedTrace (a*b) z = mixedTrace a z * b z + mixedTrace b z * a z +
      (inner ℝ (dp a z) (dx b z) + inner ℝ (dp b z) (dx a z)) := by
  have trace (u : Pair → ℝ) : mixedTrace u z =
      ∑ i : Fin 2, dir (axis i,0) (dir (0,axis i) u) z := rfl
  rw [trace,trace,trace,PiLp.inner_apply,PiLp.inner_apply]
  simp only [Fin.sum_univ_two,Real.inner_apply,(components ha z 0).1,(components ha z 0).2,
    (components hb z 0).1,(components hb z 0).2,(components ha z 1).1,(components ha z 1).2,
    (components hb z 1).1,(components hb z 1).2,dir_cross ha hb,Pi.add_apply,Pi.mul_apply]
  ring

def adjointTerm (a b : Pair → ℝ) (z : Pair) :=
  mixedTrace a z*b z + inner ℝ (dp a z) (dx b z)

theorem combination (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (c : ℝ) :
    mixedTrace (residue c (a*b)) + skew a b = fun z => 2 * adjointTerm a b z := by
  rw [trace_const]
  funext z
  rw [Pi.add_apply,trace_mul ha hb,skew,adjointTerm]
  ring

end Helmholtz.StaticConstruction.Standard.Fixed
end
