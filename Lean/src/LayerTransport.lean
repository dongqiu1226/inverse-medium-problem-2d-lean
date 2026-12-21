import ShrinkingPotential

/-!
Lemma 2.1 and Appendix A, transfer before convexification.
The metric is changed only on ker(df). In that subspace both terms
involving dm(y) df(y) vanish identically. The admissible C¹ distance
therefore depends on the curvature margin via ‖df‖, and has no cost
involving the full norm of the second derivative of f.
-/
noncomputable section
open Set Filter
open scoped Topology
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding

def forceCost (C : ℝ) := C*(1+C^2)
def tolerance (C G : ℝ) := 1 / (C*G*forceCost C)

variable {m n f : Fn} {C ε G : ℝ} {x : Plane}

theorem tolerance_positive (hC : 0 < C) (hG : 0 < G) : 0 < tolerance C G := by
  unfold tolerance forceCost
  positivity

theorem force_identity (hm : Coefficient m C) (hn : Coefficient n C) (x y : Plane) :
    inner ℝ y (force m x - force n x) =
      (1/m x)*((fderiv ℝ m x-fderiv ℝ n x) y +
        (n x-m x)*inner ℝ y (force n x)) := by
  have hp := hm.pos x
  have hq := hn.pos x
  rw [inner_sub_right,force_inner,force_inner,ContinuousLinearMap.sub_apply]
  field_simp
  <;> ring

theorem force_distance (hm : Coefficient m C) (hn : Coefficient n C)
    (hε : 0 ≤ ε) (hc : C1Close m n ε) (x : Plane) :
    ‖force m x-force n x‖ ≤ forceCost C*ε := by
  let v := force m x-force n x
  have hp := hm.pos x
  have hC := hm.cp
  have ha : |(fderiv ℝ m x-fderiv ℝ n x) v| ≤ ε*‖v‖ := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ m x-fderiv ℝ n x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hc x).2 (norm_nonneg _))
  have hb : |(n x-m x)*inner ℝ v (force n x)| ≤ ε*(‖v‖*C^2) := by
    rw [abs_mul,abs_sub_comm]
    exact mul_le_mul (hc x).1
      ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (force_bound hn x) (norm_nonneg _))) (abs_nonneg _) hε
  have hi : ‖v‖^2 ≤ forceCost C*ε*‖v‖ := by
    have hw : inner ℝ v v = _ := force_identity hm hn x v
    rw [← real_inner_self_eq_norm_sq,hw]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_of_pos (div_pos zero_lt_one hp)]
    refine (mul_le_mul (hm.inv x) ((abs_add_le _ _).trans (add_le_add ha hb))
      (abs_nonneg _) hC.le).trans_eq ?_
    unfold forceCost
    ring
  change ‖v‖ ≤ _
  rcases (norm_nonneg v).eq_or_lt with hv | hv
  · rw [← hv]
    unfold forceCost
    positivity
  · exact le_of_mul_le_mul_right (by simpa only [sq] using hi) hv

theorem tolerance_product (hC : 0 < C) (hG : 0 < G) :
    G * (forceCost C * tolerance C G) = 1/C := by
  have hp : 0 < forceCost C := by unfold forceCost; positivity
  unfold tolerance
  field_simp

theorem tangent_transfer (hm : Coefficient m C) (hn : Coefficient n C)
    (hG : 0 < G) (hc : C1Close m n (tolerance C G)) (hf : Layer n f x)
    (hg : ‖fderiv ℝ f x‖ ≤ G) (y : Plane) (hy : fderiv ℝ f x y = 0) :
    (1/C/2)*‖y‖^2 ≤ metricHessian m f x y := by
  have hC := hm.cp
  have he := force_distance hm hn (tolerance_positive hC hG).le hc x
  have hb : |fderiv ℝ f x (force m x-force n x)| ≤ 1/C := by
    rw [← Real.norm_eq_abs,← tolerance_product hC hG]
    exact ((fderiv ℝ f x).le_opNorm _).trans (mul_le_mul hg he (norm_nonneg _) hG.le)
  have hl := (abs_le.mp hb).1
  rw [map_sub] at hl
  have hu : 1/C ≤ n x := by
    rw [div_le_iff₀ hC,mul_comm]
    exact (div_le_iff₀ (hn.pos _)).mp (hn.inv _)
  have hi := (mul_le_mul_of_nonneg_right hu (sq_nonneg ‖y‖)).trans (hf.tangent y hy)
  rw [metricHessian,hy,mul_zero,sub_zero] at hi ⊢
  linarith [mul_le_mul_of_nonneg_right hl (sq_nonneg ‖y‖)]

def scaleValue (a : ℝ) (f : Fn) (x : Plane) := a*f x

theorem scale_grad (a : ℝ) (hf : TwiceAt f x) :
    fderiv ℝ (scaleValue a f) =ᶠ[𝓝 x] fun z => a • fderiv ℝ f z := by
  filter_upwards [hf.near] with y hy
  exact (hy.hasFDerivAt.const_smul a).fderiv

theorem scale_second (a : ℝ) (hf : TwiceAt f x) :
    fderiv ℝ (fderiv ℝ (scaleValue a f)) x = a • fderiv ℝ (fderiv ℝ f) x := by
  rw [(scale_grad a hf).fderiv_eq]
  exact (hf.second.hasFDerivAt.const_smul a).fderiv

theorem scale_twice (a : ℝ) (hf : TwiceAt f x) : TwiceAt (scaleValue a f) x :=
  ⟨hf.near.mono (fun _ hy => hy.const_mul a),
    (hf.second.const_smul a).congr_of_eventuallyEq (scale_grad a hf)⟩

theorem scale_metric (a : ℝ) (m : Fn) (hf : TwiceAt f x) (y : Plane) :
    metricHessian m (scaleValue a f) x y = a*metricHessian m f x y := by
  rw [metricHessian,scale_second a hf,(scale_grad a hf).self_of_nhds]
  simp only [metricHessian,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

/-- The constant 2 C² merely restores the normalization of Layer
for the new metric m. It is independent of the smooth approximation. -/
theorem transport_layer (hm : Coefficient m C) (hn : Coefficient n C) (hG : 0 < G)
    (hc : C1Close m n (tolerance C G)) (hf : Layer n f x)
    (ht : ∀ᶠ y in 𝓝 x, TwiceAt f y) (hg : ‖fderiv ℝ f x‖ ≤ G) :
    Layer m (scaleValue (2*C^2) f) x := by
  have hC := hm.cp
  have ha : 0 < 2*C^2 := by positivity
  have hd := (scale_grad (2*C^2) hf.twice).self_of_nhds
  refine ⟨scale_twice _ hf.twice,?_,?_,?_⟩
  · have hu : fderiv ℝ (fderiv ℝ (scaleValue (2*C^2) f)) =ᶠ[𝓝 x]
        fun y => (2*C^2) • fderiv ℝ (fderiv ℝ f) y :=
      ht.mono (fun _ hy => scale_second _ hy)
    exact ((continuousAt_const (y := 2*C^2)).smul hf.continuous2).congr_of_eventuallyEq hu
  · rw [hd]
    exact smul_ne_zero ha.ne' hf.regular
  · intro y hy
    rw [hd,ContinuousLinearMap.smul_apply,smul_eq_mul] at hy
    have hy' := (mul_eq_zero.mp hy).resolve_left ha.ne'
    rw [scale_metric _ _ hf.twice]
    calc
      _ ≤ C*‖y‖^2 := mul_le_mul_of_nonneg_right (hm.upper x) (sq_nonneg _)
      _ = (2*C^2)*((1/C/2)*‖y‖^2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (tangent_transfer hm hn hG hc hf hg y hy') ha.le

#print axioms tolerance_positive
#print axioms force_identity
#print axioms force_distance
#print axioms tolerance_product
#print axioms tangent_transfer
#print axioms scale_grad
#print axioms scale_second
#print axioms scale_twice
#print axioms scale_metric
#print axioms transport_layer

end Helmholtz.Concentration.Shortening.Rounding
end
