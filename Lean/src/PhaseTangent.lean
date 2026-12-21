import PhaseTaylor

/-!
Lemma 5.4. The derivative in the first endpoint is the true real
derivative of the two-variable phase at fixed second endpoint. The
periodic interpolation inequality below uses a four-point stencil.
-/
noncomputable section
namespace Helmholtz.Simple.PhaseLift
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000


private abbrev AxisOp₁ := Pair →L[ℝ] ℝ
private abbrev AxisOp₂ := Pair →L[ℝ] AxisOp₁
private abbrev AxisOp₃ := Pair →L[ℝ] AxisOp₂

local instance : NormedAddCommGroup AxisOp₁ := inferInstance
local instance : NormedSpace ℝ AxisOp₁ := inferInstance
local instance : NormedAddCommGroup AxisOp₂ := inferInstance
local instance : NormedSpace ℝ AxisOp₂ := inferInstance
local instance : NormedAddCommGroup AxisOp₃ := inferInstance
local instance : NormedSpace ℝ AxisOp₃ := inferInstance

def firstAxis : Pair := (1,0)
def tangent (p : Phase) (x y : ℝ) := deriv (fun s => p s y) x

theorem axis_norm : ‖firstAxis‖ = 1 := by norm_num [firstAxis,Prod.norm_def]

theorem tangent_eq {p : Phase} {M : ℝ} (hc : Regular p M) (x y : ℝ) :
    tangent p x y = D₁ p (x,y) firstAxis := by
  have hg : HasDerivAt (fun s : ℝ => (s,y)) firstAxis x :=
    (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)
  exact ((hc.1 (x,y)).hasFDerivAt.comp_hasDerivAt x hg).deriv

theorem tangent_cont {p : Phase} {M : ℝ} (hc : Regular p M) : Joint (tangent p) := by
  have he : Function.uncurry (tangent p) =
      fun z => D₁ p z firstAxis := funext fun z => tangent_eq hc z.1 z.2
  unfold Joint
  rw [he]
  exact hc.2.1.continuous.clm_apply continuous_const

theorem axis_lipschitz {p : Phase} {M : ℝ} (hc : Regular p M) (x : Pair) (t : ℝ) :
    |D₄ p (line x firstAxis t) firstAxis firstAxis firstAxis firstAxis -
      D₄ p (line x firstAxis 0) firstAxis firstAxis firstAxis firstAxis| ≤ M * |t| := by
  let e := firstAxis
  let A := D₄ p (line x e t) - D₄ p (line x e 0)
  have hn : ‖e‖ = 1 := axis_norm
  have he : ‖line x e t-line x e 0‖ = |t| := by
    simp [line,norm_smul,hn,Real.norm_eq_abs]
  have ha : ‖A‖ ≤ M * |t| := by
    have h := hc.2.2.2.2 (line x e t) (line x e 0)
    rwa [he] at h
  have h₁ := A.le_opNorm e
  have h₂ := (A e).le_opNorm e
  have h₃ := (A e e).le_opNorm e
  have h₄ := (A e e e).le_opNorm e
  simp only [hn,mul_one] at h₁ h₂ h₃ h₄
  rw [← Real.norm_eq_abs]
  exact h₄.trans (h₃.trans (h₂.trans (h₁.trans ha)))

theorem tangent_stencil {p : Phase} {M r : ℝ} (hc : Regular p M)
    (hm : 0 ≤ M) (hr : 0 ≤ r) (x y : ℝ) :
    |stencil (fun t => p (x+t) y) r - 12*r*tangent p x y| ≤ 80*M*r^5 := by
  let e := firstAxis
  let z : Pair := (x,y)
  have he : (fun t => p (x+t) y) = fun t => Function.uncurry p (line z e t) := by
    funext t
    simp [z,e,line,firstAxis]
  rw [he,tangent_eq hc]
  have ht := taylor_four hm (line_deriv hc.1 z e)
    (fun t => evaluate_deriv (line_deriv hc.2.1 z e t) e)
    (fun t => evaluate_deriv (evaluate_deriv (line_deriv hc.2.2.1 z e t) e) e)
    (fun t => evaluate_deriv (evaluate_deriv
      (evaluate_deriv (line_deriv hc.2.2.2.1 z e t) e) e) e) (axis_lipschitz hc z)
  have hz : line z e 0 = z := by simp [line]
  simp only [hz] at ht
  exact stencil_error hr ht

theorem point_energy {a b c d t E : ℝ}
    (h : |a-8*b+8*c-d-t| ≤ E) :
    t^2 ≤ 260*(a^2+b^2+c^2+d^2) + 2*E^2 := by
  have hs : (a-8*b+8*c-d)^2 ≤ 130*(a^2+b^2+c^2+d^2) := by
    nlinarith only [sq_nonneg (8*a+b),sq_nonneg (8*a-c),sq_nonneg (a+d),
      sq_nonneg (8*b+8*c),sq_nonneg (b-8*d),sq_nonneg (c+8*d)]
  have he := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at he
  nlinarith only [hs,he,sq_nonneg (2*(a-8*b+8*c-d)-t)]

theorem tangent_point {p : Phase} {M r : ℝ} (hc : Regular p M)
    (hm : 0 ≤ M) (hr : 0 ≤ r) (x y : ℝ) :
    (12*r)^2 * tangent p x y ^ 2 ≤
      260 * (p (x+(-2*r)) y ^ 2 + p (x+(-r)) y ^ 2 +
        p (x+r) y ^ 2 + p (x+2*r) y ^ 2) + 2*(80*M*r^5)^2 := by
  rw [← mul_pow]
  exact point_energy (tangent_stencil hc hm hr x y)

#print axioms axis_norm
#print axioms tangent_eq
#print axioms tangent_cont
#print axioms axis_lipschitz
#print axioms tangent_stencil
#print axioms point_energy
#print axioms tangent_point
end Helmholtz.Simple.PhaseLift
end
