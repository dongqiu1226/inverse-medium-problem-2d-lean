import Helmholtz.P1S6Leading
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Lemma 6.3, lines 2513–2555. Class C. Commute differentiation
in the initial data (including the rescaled perturbation parameter)
with time differentiation, using symmetry of the real Hessian. -/
noncomputable section
open scoped ContDiff
namespace Helmholtz.Instability.P1Flow

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f v : ℝ → E → F}

theorem space_eq (hf : ContDiff ℝ ∞ (Function.uncurry f)) (t : ℝ) :
    fderiv ℝ (f t) = fun y => (fderiv ℝ (Function.uncurry f) (t,y)).comp
      (ContinuousLinearMap.inr ℝ ℝ E) := by
  funext y
  exact (((contDiff_infty_iff_fderiv.mp hf).1 (t,y)).hasFDerivAt.comp y
    (hasFDerivAt_prodMk_right t y)).fderiv

theorem space_smooth (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (Function.uncurry fun t => fderiv ℝ (f t)) := by
  have he : (Function.uncurry fun t => fderiv ℝ (f t)) = fun z : ℝ × E =>
      (fderiv ℝ (Function.uncurry f) z).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    funext ⟨t,y⟩
    exact congrFun (space_eq hf t) y
  rw [he]
  exact (contDiff_infty_iff_fderiv.mp hf).2.clm_comp contDiff_const

set_option maxHeartbeats 640000 in
theorem swap (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (hv : ∀ t x, HasDerivAt (fun s => f s x) (v t x) t) (t : ℝ) (x : E) :
    HasDerivAt (fun s => fderiv ℝ (f s) x) (fderiv ℝ (v t) x) t := by
  let g := Function.uncurry f
  let L := ContinuousLinearMap.inr ℝ ℝ E
  let e : ℝ × E := (1,0)
  have ht (y : E) : HasDerivAt (fun s => (s,y)) e t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t y)
  have hg := (contDiff_infty_iff_fderiv.mp hf)
  have hgg : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) (t,x)) (t,x) :=
    ((contDiff_infty_iff_fderiv.mp hg.2).1 _).hasFDerivAt
  have hvel : v t = fun y => fderiv ℝ g (t,y) e := by
    funext y
    have hd : HasFDerivAt g (fderiv ℝ g (t,y)) (t,y) := (hg.1 _).hasFDerivAt
    have hs := hd.comp_hasDerivAt t (ht y)
    exact (hv t y).unique hs
  have hsym : IsSymmSndFDerivAt ℝ g (t,x) := by
    exact ((contDiff_infty.mp hf 2).contDiffAt).isSymmSndFDerivAt
      (by rw [minSmoothness_of_isRCLikeNormedField];norm_num)
  have hd := (hgg.comp x (hasFDerivAt_prodMk_right t x)).clm_apply
    (hasFDerivAt_const e x)
  have hi := (hgg.comp_hasDerivAt t (ht x)).clm_comp (hasDerivAt_const t L)
  have he : fderiv ℝ (v t) x = (fderiv ℝ (fderiv ℝ g) (t,x) e).comp L := by
    rw [hvel]
    refine hd.fderiv.trans ?_
    ext y
    simpa [L] using hsym ((ContinuousLinearMap.inr ℝ ℝ E) y) e
  rw [he]
  simp_rw [space_eq hf]
  simpa [g,L] using hi

#print axioms space_eq
#print axioms space_smooth
#print axioms swap
end Helmholtz.Instability.P1Flow

