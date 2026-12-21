import PhaseBand

/-!
Lemma 5.4. Derive the line-jet hypothesis from the C⁴,¹ condition on
the two-variable travel-time difference. The fourth derivative is a
nested continuous linear map. There is no fifth derivative in this file.
-/
noncomputable section
namespace Helmholtz.Simple.PhaseLift
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000

abbrev Pair := ℝ × ℝ
private abbrev Op₁ := Pair →L[ℝ] ℝ
private abbrev Op₂ := Pair →L[ℝ] Op₁
private abbrev Op₃ := Pair →L[ℝ] Op₂

local instance : NormedAddCommGroup Op₁ := inferInstance
local instance : NormedSpace ℝ Op₁ := inferInstance
local instance : NormedAddCommGroup Op₂ := inferInstance
local instance : NormedSpace ℝ Op₂ := inferInstance
local instance : NormedAddCommGroup Op₃ := inferInstance
local instance : NormedSpace ℝ Op₃ := inferInstance

def D₁ (p : Phase) := fderiv ℝ (Function.uncurry p)
def D₂ (p : Phase) := fderiv ℝ (D₁ p)
def D₃ (p : Phase) := fderiv ℝ (D₂ p)
def D₄ (p : Phase) := fderiv ℝ (D₃ p)

def Regular (p : Phase) (M : ℝ) : Prop :=
  Differentiable ℝ (Function.uncurry p) ∧ Differentiable ℝ (D₁ p) ∧
  Differentiable ℝ (D₂ p) ∧ Differentiable ℝ (D₃ p) ∧
  ∀ x y : Pair, ‖D₄ p x-D₄ p y‖ ≤ M*‖x-y‖

def line (x u : Pair) (s : ℝ) := x+s • u

theorem line_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Pair → E}
    (hf : Differentiable ℝ f) (x u : Pair) (t : ℝ) :
    HasDerivAt (fun s => f (line x u s)) (fderiv ℝ f (line x u t) u) t := by
  have hl : HasDerivAt (line x u) u t := by
    simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const u).const_add x
  exact (hf _).hasFDerivAt.comp_hasDerivAt t hl

theorem evaluate_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → Pair →L[ℝ] E} {g : Pair →L[ℝ] E} {t : ℝ} (h : HasDerivAt f g t)
    (u : Pair) : HasDerivAt (fun s => f s u) (g u) t :=
  (ContinuousLinearMap.apply ℝ E u).hasFDerivAt.comp_hasDerivAt t h

theorem fourth_change {p : Phase} {M : ℝ} (hc : Regular p M)
    (x u : Pair) (s : ℝ) :
    |D₄ p (line x u (s+1)) u u u u - D₄ p (line x u s) u u u u| ≤ M * ‖u‖^5 := by
  let A := D₄ p (line x u (s+1)) - D₄ p (line x u s)
  have he : line x u (s+1) - line x u s = u := by
    unfold line
    rw [add_smul,one_smul]
    abel
  have ha : ‖A‖ ≤ M * ‖u‖ := by
    have h := hc.2.2.2.2 (line x u (s+1)) (line x u s)
    rwa [he] at h
  have h₁ := (A.le_opNorm u).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  have h₂ := ((A u).le_opNorm u).trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
  have h₃ := ((A u u).le_opNorm u).trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))
  have h₄ := ((A u u u).le_opNorm u).trans (mul_le_mul_of_nonneg_right h₃ (norm_nonneg _))
  rw [← Real.norm_eq_abs]
  exact h₄.trans_eq (by ring)

theorem directional_of_regular {p : Phase} {M : ℝ} (hm : 0 ≤ M)
    (hc : Regular p M) (L : ℝ) : Directional p L M := by
  intro x _ y _ u v
  let z : Pair := (x,y)
  let w : Pair := (u,v)
  refine ⟨fun t => D₁ p (line z w t) w,fun t => D₂ p (line z w t) w w,
    fun t => D₃ p (line z w t) w w w,fun t => D₄ p (line z w t) w w w w,
    fun t => line_deriv hc.1 z w t,
    fun t => evaluate_deriv (line_deriv hc.2.1 z w t) w,
    fun t => evaluate_deriv (evaluate_deriv (line_deriv hc.2.2.1 z w t) w) w,
    fun t => evaluate_deriv (evaluate_deriv
      (evaluate_deriv (line_deriv hc.2.2.2.1 z w t) w) w) w,?_⟩
  intro t
  have hw : ‖w‖ ≤ |u|+|v| := by
    simp only [w,Prod.norm_def,Real.norm_eq_abs]
    exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  exact (fourth_change hc z w t).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 5) hm)

theorem single_regular {p : Phase} {M L r : ℝ} (hc : Regular p M)
    (hpx : ∀ y, Function.Periodic (fun x => p x y) L)
    (hpy : ∀ x, Function.Periodic (p x) L)
    (hz : ∀ y ∈ Icc (0:ℝ) L, p y y = 0)
    (hm : 0 ≤ M) (hr : 0 < r) (hs : 5*r ≤ L) (hr₅ : M*(2*r)^5 ≤ 1/2)
    (he : 76880 * boxMass L (discrepancy p) < r^2) :
    (2/π)^2 * boxMass L (fun x y => p x y ^ 2) ≤ boxMass L (discrepancy p) := by
  have hl := single_frequency hc.1.continuous hpx hpy hz (directional_of_regular hm hc L)
    hm hr hs hr₅ he
  exact lifted_energy hc.1.continuous (by linarith) hl

#print axioms line_deriv
#print axioms evaluate_deriv
#print axioms fourth_change
#print axioms directional_of_regular
#print axioms single_regular
end Helmholtz.Simple.PhaseLift
end
