import ConvexJet

/-!
Appendix A, regular layers. The correction is realized by the actual
scalar function exp(A f); it is not an independently prescribed jet.
Constants are for a regular region with the indicated derivative and
transverse-speed controls, not implicitly uniform up to the singular point.
-/
noncomputable section
open Set Filter
open scoped Topology
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening

def exponential (A : ℝ) (f : Plane → ℝ) (x : Plane) := Real.exp (A*f x)

theorem line_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Plane → E) {x : Plane} (hf : DifferentiableAt ℝ f x) (v : Plane) :
    HasDerivAt (fun s : ℝ => f (x+s • v)) (fderiv ℝ f x v) 0 := by
  have hp : HasDerivAt (fun s : ℝ => x+s • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have h : DifferentiableAt ℝ f (x + (0:ℝ) • v) := by simpa using hf
  simpa only [zero_smul,add_zero,Function.comp_def] using
    h.hasFDerivAt.comp_hasDerivAt 0 hp

theorem exponential_first (A : ℝ) {f : Plane → ℝ} {x : Plane}
    (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ (exponential A f) x = (A * Real.exp (A*f x)) • fderiv ℝ f x := by
  have h₀ : DifferentiableAt ℝ (exponential A f) x := (hf.const_mul A).exp
  ext y
  have hd := (line_at _ h₀ y).unique ((line_at _ hf y).const_mul A).exp
  rw [ContinuousLinearMap.smul_apply, smul_eq_mul,hd]
  simp only [zero_smul, add_zero]
  ring

theorem exponential_second (A : ℝ) {f : Plane → ℝ} {x : Plane}
    (hf : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z)
    (hd : DifferentiableAt ℝ (fderiv ℝ f) x) (v : Plane) :
    fderiv ℝ (fderiv ℝ (exponential A f)) x v v =
      A * Real.exp (A*f x) * (fderiv ℝ (fderiv ℝ f) x v v + A*(fderiv ℝ f x v)^2) := by
  let L := fun z => (A * Real.exp (A*f z)) • fderiv ℝ f z
  have he : fderiv ℝ (exponential A f) =ᶠ[𝓝 x] L :=
    hf.mono fun _ hy => exponential_first A hy
  rw [he.fderiv_eq]
  have h₀ := hf.self_of_nhds
  have hL : DifferentiableAt ℝ L x := (((h₀.const_mul A).exp).const_mul A).smul hd
  let ev := ContinuousLinearMap.apply ℝ ℝ v
  have h₁ := ev.hasFDerivAt.comp_hasDerivAt 0 (line_at _ hL v)
  have h₂ := ev.hasFDerivAt.comp_hasDerivAt 0 (line_at _ hd v)
  have hs := (((line_at _ h₀ v).const_mul A).exp.const_mul A).mul h₂
  have hz : HasDerivAt (fun t : ℝ => ev (L (x+t • v)))
      (A*Real.exp (A*f x) * (fderiv ℝ (fderiv ℝ f) x v v + A*(fderiv ℝ f x v)^2)) 0 := by
    convert! hs using 1 <;> simp [L,ev,Function.comp_def] <;> ring
  exact h₁.unique hz

theorem exponential_metric (A : ℝ) (m : Plane → ℝ) {f : Plane → ℝ} {x : Plane}
    (hf : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z)
    (hd : DifferentiableAt ℝ (fderiv ℝ f) x) (v : Plane) :
    metricHessian m (exponential A f) x v =
      A * Real.exp (A*f x) * (metricHessian m f x v + A*(fderiv ℝ f x v)^2) := by
  rw [metricHessian,exponential_second A hf hd,exponential_first A hf.self_of_nhds,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul,smul_eq_mul,metricHessian]
  ring

def rateForLayer (C δ D B : ℝ) :=
  gain (1/C) (jetCost C (Real.sqrt C/δ) D) B

/-- Lower bound on H(exp(A f)), uniform once a regular region's D, B,
curvature margin δ, time bound T and the coefficient bound C are fixed.
The factor exp(-A T) uses the orientation f = -t. -/
theorem regular_convexity {m f : Plane → ℝ} {R C δ D B T t : ℝ}
    {P : ℝ → ℝ} {X p : Family} {F V U : ℝ → Plane}
    (hm : Coefficient m C) (h : Arrival f P X t) (a : Motion m R P X p t F V U)
    (ht : t ≤ T) (hδ : 0 < δ) (s : ℝ) (hk : δ^2 ≤ bend m (X t s) (F s))
    (hf : ∀ᶠ z in 𝓝 (X t s), DifferentiableAt ℝ f z)
    (hd : ‖fderiv ℝ (fderiv ℝ f) (X t s)‖ ≤ D) (hb : ‖V s‖ ≤ B) (y : Plane) :
    let A := rateForLayer C δ D B
    0 < A ∧ A*Real.exp (-A*T)*(1/C/4)*‖y‖^2 ≤
      metricHessian m (exponential A f) (X t s) y := by
  let J := jetCost C (Real.sqrt C/δ) D
  let A := rateForLayer C δ D B
  have hC := hm.cp
  have hD := (norm_nonneg (fderiv ℝ (fderiv ℝ f) (X t s))).trans hd
  have hJ : 0 ≤ J := by unfold J jetCost; positivity
  have hμ : 0 < 1/C := by positivity
  have hA : 0 < A := gain_pos hμ hJ
  have hG := h.normal_control a hm hδ s hk
  have hv := h.material a s
  have htan (v : Plane) (hv' : fderiv ℝ f (X t s) v = 0) :
      (1/C)*‖v‖^2 ≤ metricHessian m f (X t s) v := by
    rw [h.tangent_metric a hm s v hv']
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [div_le_iff₀ hC,mul_comm]
    exact (div_le_iff₀ (hm.pos _)).mp (hm.inv _)
  have hq : (1/C)/4*‖y‖^2 ≤ metricHessian m f (X t s) y +
      A*(fderiv ℝ f (X t s) y)^2 := convex_correction hμ hJ hv hb htan
        (form_cost hm hG hd) y
  refine ⟨hA,?_⟩
  change A*Real.exp (-A*T)*(1/C/4)*‖y‖^2 ≤ metricHessian m (exponential A f) (X t s) y
  rw [exponential_metric A m hf (h.2.2 s).2,h.1, mul_neg, ← neg_mul, mul_assoc]
  apply mul_le_mul _ hq (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr hA.le))) hA.le

#print axioms line_at
#print axioms exponential_first
#print axioms exponential_second
#print axioms exponential_metric
#print axioms regular_convexity

end Helmholtz.Concentration.Shortening
end
