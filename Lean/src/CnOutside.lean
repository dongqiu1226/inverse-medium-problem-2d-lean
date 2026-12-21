import CnModeComparison

/-!
Lemma 2.3, lines 142–158 and 530–536. Verify the free exterior equation on the actual scattered wave by subtracting the smooth incident exponential from the total field. No smoothness of the medium at the unit circle is required.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison


variable {k α : ℝ} {n : Medium} {v : Field}

theorem line_C2 (hv : ContDiff ℝ 2 v) (x e : Plane) :
    ContDiff ℝ 2 (fun t : ℝ ↦ v (x+t • e)) :=
  hv.comp (contDiff_const.add (contDiff_id.smul contDiff_const))

theorem second_sub {f g : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    iteratedDeriv 2 (f-g) 0 = iteratedDeriv 2 f 0 - iteratedDeriv 2 g 0 := by
  have hu : deriv (f-g) = deriv f-deriv g := by
    funext s
    exact (((hf.differentiable (by norm_num) s).hasDerivAt).sub
      (hg.differentiable (by norm_num) s).hasDerivAt).deriv
  have hh {F : ℝ → ℂ} (h : ContDiff ℝ 2 F) : Differentiable ℝ (deriv F) := by
    have h₁ : ContDiff ℝ 1 (fderiv ℝ F) := h.fderiv_right (by norm_num)
    have h₂ : ContDiff ℝ 1 (deriv F) := h₁.clm_apply contDiff_const
    exact h₂.differentiable one_ne_zero
  have he (F : ℝ → ℂ) : iteratedDeriv 2 F = deriv (deriv F) := by
    rw [iteratedDeriv_succ (n := 1),iteratedDeriv_one]
  rw [he,he,he,hu]
  exact (((hh hf 0).hasDerivAt).sub (hh hg 0).hasDerivAt).deriv

theorem laplace_sub {w : Field} (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w) (x : Plane) :
    laplace (v-w) x = laplace v x-laplace w x := by
  have he (e : Plane) : iteratedDeriv 2 (fun t : ℝ ↦ (v-w) (x+t • e)) 0 =
      iteratedDeriv 2 (fun t : ℝ ↦ v (x+t • e)) 0 -
      iteratedDeriv 2 (fun t : ℝ ↦ w (x+t • e)) 0 :=
    second_sub (line_C2 hv x e) (line_C2 hw x e)
  rw [laplace,laplace,laplace,he,he]
  ring

theorem incident_smooth (k α : ℝ) : ContDiff ℝ 2 (inc k α) := by
  unfold inc turn projection
  simp only [← Complex.ofRealCLM_apply]
  fun_prop

theorem plane_line_deriv (x e : Plane) (k α s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ inc k α (x+t • e))
      (inc k α (x+s • e) * (((k*projection α e:ℝ):ℂ)*Complex.I)) s := by
  have he : (fun t : ℝ ↦ projection α (x+t • e)) =
      (fun t ↦ projection α x+t*projection α e) := by
    funext t
    simp only [projection,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  have hh : HasDerivAt (fun t : ℝ ↦ projection α (x+t • e)) (projection α e) s := by
    rw [he]
    simpa using ((hasDerivAt_id' s).mul_const (projection α e)).const_add (projection α x)
  have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hh.const_mul k)
  exact (hc.mul_const Complex.I).cexp

theorem plane_line_second (x e : Plane) (k α : ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ inc k α (x+t • e)) 0 =
      -(k:ℂ)^2 * (projection α e:ℂ)^2 * inc k α x := by
  have he : deriv (fun t : ℝ ↦ inc k α (x+t • e)) =
      (fun t ↦ inc k α (x+t • e) * (((k*projection α e:ℝ):ℂ)*Complex.I)) :=
    funext fun t ↦ (plane_line_deriv x e k α t).deriv
  rw [iteratedDeriv_succ (n := 1),iteratedDeriv_one,he,
    ((plane_line_deriv x e k α 0).mul_const (((k*projection α e:ℝ):ℂ)*Complex.I)).deriv]
  rw [zero_smul,add_zero,Complex.ofReal_mul]
  linear_combination (inc k α x*(k:ℂ)^2*(projection α e:ℂ)^2)*Complex.I_sq

theorem laplace_inc (k α : ℝ) (x : Plane) :
    laplace (inc k α) x = -(k:ℂ)^2 * inc k α x := by
  rw [laplace,plane_line_second,plane_line_second]
  have h : (Real.sin α:ℂ)^2+(Real.cos α:ℂ)^2=1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq α
  simp [projection]
  rw [Complex.ofReal_sin, Complex.ofReal_cos] at h
  linear_combination (-(k:ℂ)^2*inc k α x)*h

theorem scattered_exterior (hf : ∀ x : Plane, 1 < ‖x‖ → n x = 1)
    (h : OutgoingSolution n k α v) : Exterior k 1 (v-inc k α) := by
  have hp := incident_smooth k α
  refine ⟨h.1.1.sub hp,h.2,?_⟩
  intro x hx
  have he := h.1.2 x
  rw [hf x hx,Complex.ofReal_one,mul_one] at he
  rw [laplace_sub h.1.1 hp,laplace_inc,Pi.sub_apply]
  linear_combination he

#print axioms line_C2
#print axioms second_sub
#print axioms laplace_sub
#print axioms incident_smooth
#print axioms plane_line_deriv
#print axioms plane_line_second
#print axioms laplace_inc
#print axioms scattered_exterior

end Helmholtz.Direct.Comparison
end
