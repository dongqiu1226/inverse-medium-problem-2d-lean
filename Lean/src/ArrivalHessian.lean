import NormalFrame

/-!
Appendix A, regular layers of a shortening foliation. The convention
is f(X(τ,P(τ)u)) = -τ. This gives outward increase and allows arbitrary
tangential velocity. The Hessian below is for g=m dx². The calculation
is local wherever the negative arrival time is twice differentiable.
-/
noncomputable section
open Set Filter
open scoped Topology
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening

def metricHessian (m f : Plane → ℝ) (x y : Plane) : ℝ :=
  fderiv ℝ (fderiv ℝ f) x y y -
    (fderiv ℝ m x y / m x) * fderiv ℝ f x y +
    (‖y‖^2/2)*fderiv ℝ f x (force m x)

theorem metricHessian_hom (m f : Plane → ℝ) (x y : Plane) (a : ℝ) :
    metricHessian m f x (a • y) = a^2 * metricHessian m f x y := by
  simp only [metricHessian,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,norm_smul,
    mul_pow,Real.norm_eq_abs,sq_abs]
  ring

def Arrival (f : Plane → ℝ) (P : ℝ → ℝ) (X : Family) (t : ℝ) : Prop :=
  (∀ s, f (X t s) = -t) ∧
  (∀ u, (fun a => f (position P X u a)) =ᶠ[𝓝 t] fun a => -a) ∧
  ∀ s, DifferentiableAt ℝ f (X t s) ∧ DifferentiableAt ℝ (fderiv ℝ f) (X t s)

variable {m f : Plane → ℝ} {R C t : ℝ} {P : ℝ → ℝ} {X p : Family} {F V U : ℝ → Plane}

theorem Arrival.tangent (h : Arrival f P X t) (a : Motion m R P X p t F V U)
    (hm : Coefficient m C) (s : ℝ) : fderiv ℝ f (X t s) (p t s) = 0 := by
  have hd := (h.2.2 s).1.hasFDerivAt.comp_hasDerivAt s (a.loop.dx s)
  have he : HasDerivAt (f ∘ X t) 0 s := by
    simpa only [Function.comp_def,h.1] using (hasDerivAt_const s (-t))
  have hi := hd.unique he
  rw [map_smul,smul_eq_mul] at hi
  exact (mul_eq_zero.mp hi).resolve_left (div_ne_zero (by norm_num) (hm.pos _).ne')

theorem Arrival.material (h : Arrival f P X t) (a : Motion m R P X p t F V U)
    (s : ℝ) : fderiv ℝ f (X t s) (V s) = -1 := by
  let u := s/P t
  have hp := a.loop.period
  have hu : P t*u = s := by unfold u; field_simp
  have hd := (h.2.2 (P t*u)).1.hasFDerivAt.comp_hasDerivAt t (a.dxTime u)
  have he : HasDerivAt (fun r => f (position P X u r)) (-1) t :=
    (hasDerivAt_id' t).neg.congr_of_eventuallyEq (h.2.1 u)
  simpa only [position,hu] using hd.unique he

theorem Arrival.normal (h : Arrival f P X t) (a : Motion m R P X p t F V U)
    (hm : Coefficient m C) (s : ℝ) : fderiv ℝ f (X t s) (F s) = -2*m (X t s) := by
  obtain ⟨b,hb⟩ := a.speed s
  have he := h.material a s
  rw [hb,map_add,map_smul,map_smul,h.tangent a hm,smul_zero,add_zero,smul_eq_mul,
    one_div,inv_mul_eq_div,div_eq_iff (mul_ne_zero (by norm_num) (hm.pos _).ne')] at he
  linarith

/-- Differentiate df(X)p = 0 along the spatial parameter. No value
of the unknown Hessian in a normal direction enters. -/
theorem Arrival.tangent_equation (h : Arrival f P X t) (a : Motion m R P X p t F V U)
    (hm : Coefficient m C) (s : ℝ) :
    (2/m (X t s)) * fderiv ℝ (fderiv ℝ f) (X t s) (p t s) (p t s) +
      fderiv ℝ f (X t s) (force m (X t s)) - 2*m (X t s) = 0 := by
  have hd := (h.2.2 s).2.hasFDerivAt.comp_hasDerivAt s (a.loop.dx s)
  have hv := hd.clm_apply (a.loop.dp s)
  have hz : HasDerivAt (fun r => fderiv ℝ f (X t r) (p t r)) 0 s := by
    simpa only [h.tangent a hm] using (hasDerivAt_const s (0:ℝ))
  have he := hv.unique hz
  simp only [Function.comp_def, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul,
    map_add, h.normal a hm] at he
  linarith

theorem Arrival.tangent_hessian (h : Arrival f P X t) (a : Motion m R P X p t F V U)
    (hm : Coefficient m C) (s : ℝ) :
    metricHessian m f (X t s) (p t s) = (m (X t s))^2 := by
  rw [metricHessian, h.tangent a hm, a.loop.shell, mul_zero, sub_zero]
  have hi := h.tangent_equation a hm s
  have hp := hm.pos (X t s)
  field_simp at hi
  linarith

/-- C. On every regular layer the tangential Riemannian Hessian
equals the metric. This identity has a coefficient independent of the
curvature of each layer and of the choice of tangential velocity. -/
theorem Arrival.tangent_metric (h : Arrival f P X t) (a : Motion m R P X p t F V U)
    (hm : Coefficient m C) (s : ℝ) (y : Plane)
    (hy : fderiv ℝ f (X t s) y = 0) :
    metricHessian m f (X t s) y = m (X t s) * ‖y‖^2 := by
  have hf := h.normal a hm s
  have hp := hm.pos (X t s)
  have hz : fderiv ℝ f (X t s) (F s) ≠ 0 := by rw [hf]; nlinarith
  have hF : 0 < ‖F s‖ := norm_pos_iff.mpr (fun e => hz (by rw [e,map_zero]))
  have hq : 0 < ‖p t s‖ :=
    lt_of_lt_of_le (div_pos zero_lt_one hm.cp) (momentum_bounds hm a.loop s).1
  obtain ⟨c,rfl⟩ := tangent_span hq hF (loop_normal hm a.loop s) (h.tangent a hm s) hz hy
  rw [metricHessian_hom, h.tangent_hessian a hm, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, a.loop.shell]
  ring

theorem Arrival.normal_control (h : Arrival f P X t) (a : Motion m R P X p t F V U)
    (hm : Coefficient m C) {δ : ℝ} (hd : 0 < δ) (s : ℝ)
    (hk : δ^2 ≤ bend m (X t s) (F s)) :
    ‖fderiv ℝ f (X t s)‖ ≤ Real.sqrt C/δ := by
  have hq : 0 < ‖p t s‖ :=
    lt_of_lt_of_le (div_pos zero_lt_one hm.cp) (momentum_bounds hm a.loop s).1
  exact (arrival_bound hq (loop_normal hm a.loop s) (hm.pos _) hd (h.tangent a hm s)
    (h.normal a hm s) hk).trans
      (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (hm.upper _)) hd.le)

#print axioms metricHessian_hom
#print axioms Arrival.tangent
#print axioms Arrival.material
#print axioms Arrival.normal
#print axioms Arrival.tangent_equation
#print axioms Arrival.tangent_hessian
#print axioms Arrival.tangent_metric
#print axioms Arrival.normal_control

end Helmholtz.Concentration.Shortening
end
