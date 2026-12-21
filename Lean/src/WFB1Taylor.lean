import WFB1PathCalculus

/-!
Class C, Lemma 5.5, source/main.tex 1640–1659.
One and two exact radial Taylor divisions as continuous averages of
derivatives, valid also at radius zero. Inputs are smooth functions on
the ambient space, for local use after a smooth cutoff.
-/
noncomputable section
namespace Helmholtz.WFB1.Paths
open MeasureTheory Set
open scoped ContDiff unitInterval
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

def meanLinear : C(I,ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ s, f s
  map_add' f g := by
    have h (u : C(I,ℝ)) : Integrable u volume := by
      simpa using u.continuous.continuousOn.integrableOn_compact (μ:=volume) isCompact_univ
    exact integral_add (h f) (h g)
  map_smul' a f := integral_const_mul a f

def mean : C(I,ℝ) →L[ℝ] ℝ := meanLinear.mkContinuous 1 fun f ↦ by
  rw [one_mul]
  change ‖∫ t, f t‖ ≤ ‖f‖
  simpa using norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall f.norm_coe_le_norm :
    ∀ᵐ t ∂volume, ‖f t‖ ≤ ‖f‖)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def base (r : E →L[ℝ] ℝ) (e x : E) := x - r x • e
def line (r : E →L[ℝ] ℝ) (e x : E) (s : ℝ) := base r e x + (s*r x) • e

def quotient (r : E →L[ℝ] ℝ) (e : E) (h : E → ℝ) (x : E) :=
  ∫ s : I, fderiv ℝ h (line r e x s) e

theorem line_smooth (r : E →L[ℝ] ℝ) (e : E) (n : ℕ) :
    ContDiff ℝ n (fun x ↦ (⟨fun s : I ↦ line r e x s, by unfold line; fun_prop⟩ : C(I,E))) := by
  let B := ContinuousLinearMap.const ℝ I (M:=E)
  let T : C(I,E) := ⟨fun s ↦ (s:ℝ) • e,by fun_prop⟩
  have hc : ContDiff ℝ n (base r e) := contDiff_id.sub (r.contDiff.smul contDiff_const)
  have he : (fun x ↦ (⟨fun s : I ↦ line r e x s, by unfold line; fun_prop⟩ : C(I,E))) =
      fun x ↦ B (base r e x) + r x • T := by
    funext x
    ext s
    change base r e x + ((s:ℝ) * r x) • e = base r e x + r x • ((s:ℝ) • e)
    rw [smul_smul,mul_comm]
  rw [he]
  exact (B.contDiff.comp hc).add (r.contDiff.smul contDiff_const)

theorem quotient_smooth (r : E →L[ℝ] ℝ) (e : E) {h : E → ℝ} {n : ℕ}
    (hh : ContDiff ℝ (n+1) h) : ContDiff ℝ n (quotient r e h) := by
  have hd : ContDiff ℝ n (fun z ↦ fderiv ℝ h z e) :=
    (hh.fderiv_right le_rfl).clm_apply contDiff_const
  let g : C(E,ℝ) := ⟨_,hd.continuous⟩
  exact mean.contDiff.comp ((compose_regular n g hd).comp (line_smooth r e n))

theorem quotient_zero (r : E →L[ℝ] ℝ) (e : E) (h : E → ℝ) {x : E} (hx : r x = 0) :
    quotient r e h x = fderiv ℝ h x e := by
  simp [quotient,line,base,hx]

theorem quotient_exact (r : E →L[ℝ] ℝ) (e : E) {h : E → ℝ}
    (hh : ContDiff ℝ 1 h) (x : E) :
    h x = h (base r e x) + r x * quotient r e h x := by
  let g := fun s ↦ fderiv ℝ h (line r e x s) e
  have hc : Continuous g :=
    ((hh.continuous_fderiv one_ne_zero).comp (show Continuous (line r e x) by
      unfold line; fun_prop)).clm_apply continuous_const
  have hd (s : ℝ) (_ : s ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (h ∘ line r e x) (r x * g s) s := by
    have hl : HasDerivAt (line r e x) (r x • e) s := by
      simpa only [one_mul] using! (((hasDerivAt_id' s).mul_const (r x)).smul_const e).const_add
        (base r e x)
    simpa only [map_smul,smul_eq_mul,g] using
      (hh.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s hl
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.mul hc).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc, ← integral_subtype measurableSet_Icc] at he
  have h₁ : line r e x 1 = x := by simp [line,base]
  have h₀ : line r e x 0 = base r e x := by simp [line]
  simp only [Function.comp_apply,h₁,h₀] at he
  exact (sub_eq_iff_eq_add'.mp he.symm)

theorem second_quotient (r : E →L[ℝ] ℝ) (e : E) (he : r e = 1) {h : E → ℝ}
    (hh : ContDiff ℝ 4 h) :
    ∃ b : E → ℝ, ContDiff ℝ 2 b ∧ ∀ x,
      h x = h (base r e x) + r x * fderiv ℝ h (base r e x) e + (r x)^2 * b x := by
  have hq : ContDiff ℝ 3 (quotient r e h) := quotient_smooth r e (n:=3) hh
  refine ⟨quotient r e (quotient r e h),quotient_smooth r e (n:=2) hq,fun x ↦ ?_⟩
  have hx : r (base r e x) = 0 := by simp [base,he]
  have h₁ := quotient_exact r e (hh.of_le (by norm_num)) x
  have h₂ := quotient_exact r e (hq.of_le (by norm_num)) x
  rw [quotient_zero r e h hx] at h₂
  rw [h₁,h₂]
  ring

#print axioms line_smooth
#print axioms quotient_smooth
#print axioms quotient_zero
#print axioms quotient_exact
#print axioms second_quotient
end Helmholtz.WFB1.Paths
end
