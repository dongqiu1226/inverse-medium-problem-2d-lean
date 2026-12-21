import FinishB4Prior

/-! Differentiation on the medium side of the convolution through
its full available order. The derivative is dominated on a compact
product, independently of higher derivatives of the mollifier. -/
noncomputable section
namespace Helmholtz.Simple.Diff.Smoothing
open Helmholtz.Data Helmholtz.Concentration.Virial
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
set_option maxHeartbeats 2200000

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : Plane → E} {w : Plane → ℝ} {r : ℝ} {l : ℕ}

def convolve (w : Plane → ℝ) (f : Plane → E) (x : Plane) :=
  Helmholtz.Concentration.Virial.average w (fun z => f (x-z))

theorem shift (hf : Continuous f) (x : Plane) :
    Continuous (fun z => f (x-z)) := hf.comp (continuous_const.sub continuous_id)

theorem commutes (hw : LocalWeight w r) (hf : Continuous f)
    (L : E →L[ℝ] F) (x : Plane) :
    L (convolve w f x) = convolve w (L ∘ f) x := by
  unfold convolve Helmholtz.Concentration.Virial.average
  dsimp only
  rw [← L.integral_comp_comm (hw.smul_int (shift hf x))] <;>
    simp only [Function.comp_apply,map_smul]

theorem differentiates (hw : LocalWeight w r) (hf : ContDiff ℝ 1 f) :
    fderiv ℝ (convolve w f) = convolve w (fderiv ℝ f) := by
  funext x
  let P := fun y z : Plane => w z • f (y-z)
  let Q := fun y z : Plane => w z • fderiv ℝ f (y-z)
  have hd := hf.continuous_fderiv one_ne_zero
  have hi (y : Plane) : Integrable (P y) volume := hw.smul_int (shift hf.continuous y)
  have hj : Integrable (Q x) volume := hw.smul_int (shift hd x)
  let T := fun p : Plane × Plane => fderiv ℝ f (p.1-p.2)
  have hc : Continuous T := hd.comp (continuous_fst.sub continuous_snd)
  obtain ⟨B,hB⟩ := ((isCompact_closedBall x 1).prod hw.compact.isCompact).exists_bound_of_continuousOn
    hc.continuousOn
  have hg : HasFDerivAt (convolve w f) (convolve w (fderiv ℝ f) x) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F:=P) (F':=Q) (bound:=fun z => ‖w z‖ * B) (closedBall_mem_nhds x zero_lt_one)
      (Eventually.of_forall fun y => (hi y).aestronglyMeasurable) (hi x)
      hj.aestronglyMeasurable ?_ (hw.integrable.norm.mul_const B) ?_
    · refine Eventually.of_forall fun z y hy => ?_
      by_cases hz : w z = 0
      · simp [Q,hz]
      rw [show Q y z = w z • T (y,z) from rfl,norm_smul]
      exact mul_le_mul_of_nonneg_left (hB (y,z) ⟨hy,subset_closure hz⟩) (norm_nonneg _)
    · refine Eventually.of_forall fun z y _ => ?_
      have h : HasFDerivAt (fun p => f (p-z)) (fderiv ℝ f (y-z)) y := by
        simpa [Function.comp_def] using
          ((hf.differentiable one_ne_zero (y-z)).hasFDerivAt.comp y
            ((hasFDerivAt_id (𝕜:=ℝ) y).sub_const z))
      exact h.const_smul (w z)
  exact hg.fderiv

theorem convolution_jet (hw : LocalWeight w r) (hf : ContDiff ℝ l f) :
    iteratedFDeriv ℝ l (convolve w f) = convolve w (iteratedFDeriv ℝ l f) := by
  induction l generalizing E f with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp,iteratedFDeriv_zero_eq_comp]
    exact funext (commutes hw hf.continuous
      (continuousMultilinearCurryFin0 ℝ Plane E).symm.toContinuousLinearEquiv.toContinuousLinearMap)
  | succ l ih =>
    have hf₁ : ContDiff ℝ 1 f := hf.of_le (by simp)
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv] at hf
    have hd := hf.2.2
    have hc : Continuous (iteratedFDeriv ℝ l (fderiv ℝ f)) :=
      hd.continuous_iteratedFDeriv le_rfl
    have hs (g : Plane → E) : iteratedFDeriv ℝ (l+1) g =
        (continuousMultilinearCurryRightEquiv' ℝ l Plane E).symm ∘
          iteratedFDeriv ℝ l (fderiv ℝ g) :=
      funext fun x => iteratedFDeriv_succ_eq_comp_right
    rw [hs,hs f,differentiates hw hf₁,ih hd]
    exact funext (commutes hw hc
      (continuousMultilinearCurryRightEquiv' ℝ l Plane E).symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem convolution_bound {B : ℝ} (hw : LocalWeight w r) (hf : Continuous f)
    (hb : ∀ x, ‖f x‖ ≤ B) (x : Plane) : ‖convolve w f x‖ ≤ B :=
  hw.norm_bound (shift hf x) (fun z _ => hb (x-z))

theorem convolution_control {q : ℝ → ℝ} (hw : LocalWeight w r) (hf : Continuous f)
    (h : ∀ x y, ‖f x - f y‖ ≤ q ‖x-y‖) (x y : Plane) :
    ‖convolve w f x - convolve w f y‖ ≤ q ‖x-y‖ := by
  rw [convolve,convolve,hw.sub (shift hf x) (shift hf y)]
  refine hw.norm_bound ((shift hf x).sub (shift hf y)) ?_
  intro z _
  simpa only [sub_sub_sub_cancel_right] using h (x-z) (y-z)

theorem convolution_error {B : ℝ} (hw : LocalWeight w r) (hf : Continuous f)
    (hb : 0 ≤ B) (hl : ∀ x y, ‖f x - f y‖ ≤ B * ‖x-y‖) {x : Plane} (hx : ‖x‖ ≤ 1) :
    ‖convolve w f ((1+r) • x) - f x‖ ≤ B * (2*r) := by
  have hr : 0 ≤ r := by
    by_contra! h
    have he : w = 0 := by
      funext z
      by_contra hz
      exact (norm_nonneg z).not_gt ((hw.radius hz).trans_lt h)
    have hm := hw.mass
    simp [he] at hm
  rw [convolve,hw.sub_const (shift hf _)]
  apply hw.norm_bound ((shift hf _).sub continuous_const)
  intro z hz
  apply (hl _ x).trans
  apply mul_le_mul_of_nonneg_left _ hb
  rw [add_smul,one_smul,show x+r • x-z-x = r • x-z by abel]
  have hu : ‖r • x‖ ≤ r := by
    rw [norm_smul,Real.norm_of_nonneg hr]
    exact mul_le_of_le_one_right hr hx
  exact (norm_sub_le _ _).trans (by linarith)

#print axioms convolution_jet
end Helmholtz.Simple.Diff.Smoothing
end
