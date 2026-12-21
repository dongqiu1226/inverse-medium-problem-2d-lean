import P1S5AdjointTests

/-!
Class C. Lemma 5.5, source/main.tex 1678–1684.
Use planar integration by parts for compactly supported smooth tests
away from the angular seams. No endpoint trace is needed.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
set_option maxHeartbeats 1450000

variable {b : ℝ} {G : Test 1 → OutData b} {J : Contrast → InData b}

def ds (f : ArcPair → ℝ) (z : ArcPair) := fderiv ℝ f z ((1,0) : ArcPair)

variable {f g : ArcPair → ℝ}

theorem tangent_cont (hf : ContDiff ℝ 1 f) : Continuous (ds f) :=
  (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem tangent_support (f : ArcPair → ℝ) : tsupport (ds f) ⊆ tsupport f :=
  tsupport_fderiv_apply_subset ℝ _

theorem tangent_compact (hf : HasCompactSupport f) : HasCompactSupport (ds f) := by
  refine HasCompactSupport.intro (show IsCompact (tsupport f) from hf) ?_
  intro x hx
  by_contra h
  exact hx (tangent_support f (subset_tsupport _ h))

theorem boundary_ibp (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hk : HasCompactSupport g) (hs : tsupport g ⊆ openSquare b) :
    (∫ x, g x * ds f x ∂boundaryMeasure b) = - ∫ x, ds g x * f x ∂boundaryMeasure b := by
  have hl : (∫ x, g x * ds f x ∂boundaryMeasure b) = ∫ x, g x * ds f x := by
    rw [boundary_open]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have h : g x = 0 := by by_contra h; exact hx (hs (subset_tsupport _ h))
    rw [h,zero_mul]
  have hr : (∫ x, ds g x * f x ∂boundaryMeasure b) = ∫ x, ds g x * f x := by
    rw [boundary_open]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have h : ds g x = 0 := by by_contra h; exact hx (hs (tangent_support g (subset_tsupport _ h)))
    rw [h,zero_mul]
  rw [hl,hr]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v:=((1,0):ArcPair))
    (((tangent_cont hg).mul hf.continuous).integrable_of_hasCompactSupport
      (tangent_compact hk).mul_right)
    ((hg.continuous.mul (tangent_cont hf)).integrable_of_hasCompactSupport hk.mul_right)
    ((hg.continuous.mul hf.continuous).integrable_of_hasCompactSupport hk.mul_right)
    (fun _ _ => hg.differentiable (by norm_num) _)
    (fun _ _ => hf.differentiable (by norm_num) _)

#print axioms tangent_cont
#print axioms tangent_support
#print axioms tangent_compact
#print axioms boundary_ibp
end Helmholtz.Interfaces.RayForms
end
