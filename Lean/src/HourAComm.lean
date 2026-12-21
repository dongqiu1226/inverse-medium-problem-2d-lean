import HourAPrior

/-!
One commutation across a Lipschitz coefficient, in the exact
normalization of the Hilbert-valued smoothing operator. The Schur
majorant is the first absolute moment of the chosen response.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Elliptic
open MeasureTheory Filter FourierTransform
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open scoped SchwartzMap

variable {f g : Function2} {A B C h : ℝ} {K : 𝓢(Plane,ℂ)}

def response (K : 𝓢(Plane,ℂ)) (h : ℝ) (x : Plane) :=
  ((h^2:ℝ):ℂ)⁻¹*K (h⁻¹ • x)

theorem response_action (K : 𝓢(Plane,ℂ)) (hh : 0 < h) (f : Function2) (x : Plane) :
    average K h f x = ∫ y, response K h (x-y) * f y := by
  let g := fun z => response K h z * f (x-z)
  have he : (∫ y, response K h (x-y)*f y) = ∫ z, g z := by
    rw [← integral_sub_left_eq_self g volume x]
    simp [g]
  have ht := physical_dilation h hh g
  rw [he]
  have hz : (∫ z, g (h • z)) = ((h^2:ℝ):ℂ)⁻¹ * average K h f x := by
    rw [average,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    dsimp only [g]
    rw [response,inv_smul_smul₀ hh.ne',smul_eq_mul,neg_smul,sub_eq_add_neg,mul_assoc]
  exact mul_left_cancel₀ (inv_ne_zero (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hh.ne'))) (hz.symm.trans ht)

def commPrice (K : 𝓢(Plane,ℂ)) (D : ℝ) := 1+D*moment K 1

theorem comm_pos (K : 𝓢(Plane,ℂ)) (hd : 0 ≤ A) : 0 < commPrice K A :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hd (moment_nn _ _))

theorem first_moment (K : 𝓢(Plane,ℂ)) (hh : 0 < h) (ha : 0 ≤ A) :
    Integrable (fun z => A*‖z‖*‖response K h z‖) ∧
      (∫ z, A*‖z‖*‖response K h z‖) ≤ commPrice K A*h := by
  let p := fun z : Plane => ‖z‖^(1:ℕ)*‖K z‖
  have hi : Integrable p := K.integrable_pow_mul volume 1
  have he : (fun z => A*‖z‖*‖response K h z‖) =
      fun z => (A*h*(h^2)⁻¹)*p (h⁻¹ • z) := by
    funext z
    dsimp only [p]
    rw [response,norm_mul,norm_inv,Complex.norm_of_nonneg (sq_nonneg _),pow_one,
      norm_smul,Real.norm_of_nonneg (by positivity)]
    field_simp <;> ring
  rw [he]
  refine ⟨(hi.comp_smul (inv_ne_zero hh.ne')).const_mul _,?_⟩
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume p h⁻¹ (hR:=by positivity),
    show Module.finrank ℝ Plane = 2 from finrank_euclideanSpace_fin,smul_eq_mul,inv_pow,inv_inv]
  change _ * (h^2 * moment K 1) ≤ _
  rw [show A*h*(h^2)⁻¹*(h^2 * moment K 1) = A*moment K 1*h by field_simp <;> ring]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hh.le

theorem commutator (K : 𝓢(Plane,ℂ)) (hh : 0 < h) (ha : 0 ≤ A)
    (hg : Continuous g) (hb : ∀ x, ‖g x‖ ≤ A)
    (hl : ∀ x y, ‖g x - g y‖ ≤ A*‖x-y‖) (hr : Regular f) (hf : Size f C) :
    Size (high K h (g*f)-g*high K h f) (commPrice K A*h*C) := by
  let W := fun x y => (g x-g y)*response K h (x-y)
  have hresp₀ : Continuous (response K h) :=
    continuous_const.mul (K.continuous.comp ((continuous_const (y := h⁻¹)).smul (continuous_id (X := Plane))))
  have hw : Continuous (Function.uncurry W) :=
    ((hg.comp continuous_fst).sub (hg.comp continuous_snd)).mul
      (hresp₀.comp (continuous_fst.sub continuous_snd))
  have hm (x y) : ‖W x y‖ ≤ A*‖x-y‖*‖response K h (x-y)‖ := by
    dsimp only [W]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hl _ _) (norm_nonneg _)
  have hx := hr.product hg hb
  have hy := ((hx.high_mem K h).sub ((hr.high_mem K h).product hg hb)).mem
  obtain ⟨u,hu,hC⟩ := hf
  obtain ⟨v,hv,_⟩ := hy
  obtain ⟨hi,hp⟩ := first_moment K hh ha
  have hc := mul_pos (comm_pos K ha) hh
  refine ⟨v,hv,le_trans (difference_schur W hw _ hi hm hc hp u v ?_)
    (mul_le_mul_of_nonneg_left hC hc.le)⟩
  filter_upwards [hv] with x he
  have hi₁ : Integrable (fun y => response K h (x-y)*f y) := by
    have hresp : Continuous (fun y => response K h (x-y)) := hresp₀.comp (continuous_const.sub continuous_id)
    obtain ⟨D,_,hD₀⟩ := K.decay 0 0
    have hD (x : Plane) : ‖K x‖ ≤ D := by simpa using hD₀ x
    refine (hr.2.1.norm.const_mul ((h^2)⁻¹*D)).mono'
      (hresp.mul hr.1).aestronglyMeasurable ?_
    filter_upwards with y
    rw [norm_mul,response,norm_mul,norm_inv,Complex.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hD _) (by positivity))
      (norm_nonneg _)
  have hi₂ : Integrable (fun y => response K h (x-y)*(g*f) y) := by
    have hsub := hi₁.bdd_mul hg.aestronglyMeasurable (ae_of_all _ hb)
    exact hsub.congr (by filter_upwards with y; rw [Pi.mul_apply]; ring)
  rw [he,Pi.sub_apply,high,high,Pi.sub_apply,Pi.mul_apply,Pi.mul_apply,Pi.sub_apply,
    response_action K hh,response_action K hh,
    show ∀ a b c d : ℂ, a*b-c-a*(b-d) = a*d-c by intros; ring,
    ← integral_const_mul,← integral_sub (hi₁.const_mul _) hi₂]
  apply integral_congr_ae
  filter_upwards [hu] with y hy'
  dsimp only [W]
  rw [hy',Pi.mul_apply]
  ring

end Helmholtz.Nontrapping.ShellGain.Elliptic
end
