import GeAxis

/-!
Appendix B.2. Classification A/C.
Restriction of ambient derivatives to real affine lines, including time,
metric and angular coordinate axes.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def Straight (c : ℝ → E) (v : E) := ∀ t : ℝ, HasDerivAt c v t

theorem line_derivative {f : E → F} {c : ℝ → E} {v : E} {t : ℝ}
    (hc : Straight c v) (hf : DifferentiableAt ℝ f (c t)) :
    HasDerivAt (fun s => f (c s)) (axis f v (c t)) t :=
  hf.hasFDerivAt.comp_hasDerivAt t (hc t)

theorem line_iterate {f : E → F} {c : ℝ → E} {v : E} {t : ℝ} {J n : ℕ}
    (hc : Straight c v) (hf : NearC J f (c t)) (hn : n ≤ J) :
    iteratedDeriv n (fun s => f (c s)) t = axisN f v n (c t) := by
  induction n generalizing t with
  | zero => simp [axisN]
  | succ n ih =>
    have he : iteratedDeriv n (fun s => f (c s)) =ᶠ[𝓝 t] (fun s => axisN f v n (c s)) := by
      filter_upwards [(hc t).continuousAt.tendsto.eventually hf.around] with s hs
      exact ih hs (by omega)
    have h₁ : NearC 1 (axisN f v n) (c t) := hf.iterate v (by omega)
    rw [iteratedDeriv_succ,he.deriv_eq]
    exact (line_derivative hc (h₁.diff le_rfl)).deriv

theorem line_regular {f : E → F} {c : ℝ → E} {v : E} {t : ℝ} {J : ℕ}
    (hc : Straight c v) (hf : NearC J f (c t)) :
    ∀ᶠ s in 𝓝 t, ∀ i < J,
      DifferentiableAt ℝ (iteratedDeriv i (fun r => f (c r))) s := by
  filter_upwards [(hc t).continuousAt.tendsto.eventually hf.around] with s hs
  intro i hi
  have h₁ : NearC 1 (axisN f v i) (c s) := hs.iterate v (by omega)
  apply (line_derivative hc (h₁.diff le_rfl)).differentiableAt.congr_of_eventuallyEq
  filter_upwards [(hc s).continuousAt.tendsto.eventually hs.around] with r hr
  exact line_iterate hc hr hi.le

theorem straight_id : Straight (fun x : ℝ => x) 1 := fun t => hasDerivAt_id' t

theorem NearC.smooth_line {J : ℕ} {f : ℝ → ℂ} {x : ℝ} (hf : NearC J f x) :
    SmoothAt J f x := line_regular (f := f) straight_id hf

theorem NearC.real_line {J : ℕ} {f : ℝ → ℝ} (hf : NearC J f 0) :
    RealRegular J f := line_regular (f := f) straight_id hf

def partialN (f : E → ℂ) (v : E) (n : ℕ) (x : E) :=
  axisN f v n x / (n.factorial : ℂ)

theorem normalized_line {f : E → ℂ} {c : ℝ → E} {v : E} {t : ℝ} {J n : ℕ}
    (hc : Straight c v) (hf : NearC J f (c t)) (hn : n ≤ J) :
    nc (fun s => f (c s)) t n = partialN f v n (c t) := by
  rw [nc,partialN,line_iterate hc hf hn]

theorem NearC.normalized {J i n : ℕ} {f : E → ℂ} {x : E}
    (hf : NearC J f x) (v : E) (h : i+n ≤ J) :
    NearC i (partialN f v n) x := by
  have hg : NearC i (axisN f v n) x := hf.iterate v h
  filter_upwards [hg] with y hy
  unfold partialN
  simp only [div_eq_mul_inv]
  exact hy.mul contDiffAt_const

theorem axis_div {f : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x)
    (v : E) (c : ℂ) :
    axis (fun y => f y/c) v x = axis f v x/c := by
  let L : ℂ →L[ℝ] ℂ := c⁻¹ • ContinuousLinearMap.id ℝ ℂ
  have h : (fun y => f y/c) = L ∘ f := by
    funext y
    simp [L,div_eq_mul_inv,mul_comm]
  rw [axis,h,(L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv]
  simp [L,axis,div_eq_mul_inv,mul_comm]

theorem NearC.commute_normalized {J n : ℕ} {f : E → ℂ} {x : E}
    (hf : NearC J f x) (hn : n+1 ≤ J) (v w : E) :
    axis (partialN f v n) w x = partialN (axis f w) v n x := by
  have h₁ : NearC 1 (axisN f v n) x := hf.iterate v (by omega)
  unfold partialN
  rw [axis_div (h₁.diff le_rfl),hf.commute hn]

theorem partial_congr {f g : E → ℂ} {x : E} (he : f =ᶠ[𝓝 x] g)
    (v : E) (n : ℕ) : partialN f v n =ᶠ[𝓝 x] partialN g v n := by
  filter_upwards [iterate_congr he v n] with y hy
  rw [partialN,partialN,hy]

#print axioms line_derivative
#print axioms line_iterate
#print axioms line_regular
#print axioms straight_id
#print axioms NearC.smooth_line
#print axioms NearC.real_line
#print axioms normalized_line
#print axioms NearC.normalized
#print axioms axis_div
#print axioms NearC.commute_normalized
#print axioms partial_congr
end Helmholtz.Concentration.BTwo.Ge
end
