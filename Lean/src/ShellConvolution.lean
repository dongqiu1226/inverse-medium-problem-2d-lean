import ShellLocality

/-!
Lemma 4.8. The spatial diagonal estimate for a two-dimensional
rescaled Schwartz convolution kernel. The power two in the Jacobian
is paid explicitly. No derivative estimates for an h-dependent
symbol are inferred from the fixed-symbol statement.
-/
noncomputable section
namespace Helmholtz.Nontrapping.EscapeGraph

open Set MeasureTheory Helmholtz2D.FiniteIteration

def radialTail (r : ℝ) := 1 / (1+r)^3

def convolutionKernel (b : Plane → ℂ) (h : ℝ) (x y : Plane) :=
  ((h^2 : ℝ) : ℂ)⁻¹ * b (h⁻¹ • (x-y))

theorem kernel_tail {b : Plane → ℂ} {h C δ M : ℝ} (hh : 0 < h) (hs : h ≤ 1)
    (hc : 0 < C) (hδ : 0 < δ) (hm : 0 < M)
    (decay : ∀ z, ‖z‖^(M+2) * ‖b z‖ ≤ C * radialTail ‖z‖)
    {x y : Plane} (hxy : δ ≤ dist x y) :
    ‖convolutionKernel b h x y‖ ≤ (C/δ^(M+2))*h^M * radialTail (dist x y) := by
  let z := h⁻¹ • (x-y)
  have hz : ‖z‖ = dist x y/h := by
    rw [dist_eq_norm]
    unfold z
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh),div_eq_inv_mul]
  have hsub : dist x y ≤ ‖z‖ := by
    rw [hz]
    exact (le_div_iff₀ hh).mpr (mul_le_of_le_one_right dist_nonneg hs)
  have hd : δ/h ≤ ‖z‖ := by rw [hz]; exact div_le_div_of_nonneg_right hxy hh.le
  have hr : radialTail ‖z‖ ≤ radialTail (dist x y) := by
    unfold radialTail
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hsub]) _
  have hb : (δ/h)^(M+2) * ‖b z‖ ≤ C * radialTail (dist x y) := by
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hd
      (by positivity : 0 ≤ M+2)) (norm_nonneg _)).trans
      ((decay z).trans (mul_le_mul_of_nonneg_left hr hc.le))
  have hpow : 0 < δ^(M+2) := by positivity
  have hpow' : 0 < h^M := by positivity
  rw [Real.div_rpow hδ.le hh.le,Real.rpow_add hh M,Real.rpow_two] at hb
  unfold convolutionKernel
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  change (h^2)⁻¹ * ‖b z‖ ≤ _
  field_simp [hh.ne',hpow.ne',hpow'.ne'] at hb ⊢
  nlinarith only [hb]


theorem convolution_local {q : ℕ} {D : Fin q → ℝ → L2Op}
    (b : Fin q → Plane → ℂ) (hc : ∀ j, Continuous (b j))
    (decay : ∀ P : ℝ, 0 < P → ∃ C : ℝ, 0 < C ∧
      ∀ j z, ‖z‖^P * ‖b j z‖ ≤ C * radialTail ‖z‖)
    (rep : ∀ j h, 0 < h → integralRep (D j h) (convolutionKernel (b j) h))
    {W : ℝ} (hw : 0 < W)
    (wt : ∀ x : Plane, Integrable (fun y => radialTail (dist x y)) ∧
      (∫ y, radialTail (dist x y)) ≤ W) :
    OffDiagonal D := by
  intro δ hδ M hm
  obtain ⟨C,hC,hdec⟩ := decay (M+2) (by positivity)
  refine ⟨C/δ^(M+2)*W,1,by positivity,zero_lt_one,?_⟩
  intro h hh hs j X Y hx hy sep f
  let K := convolutionKernel (b j) h
  let H := restrictKernel K X Y
  let A := C/δ^(M+2)*h^M
  have ha : 0 < A := by unfold A; positivity
  have hs₀ : 0 < A*W := mul_pos ha hw
  have hmeas : Measurable (Function.uncurry K) := by
    have hr : Continuous (fun p : Plane × Plane => h⁻¹ • (p.1-p.2)) :=
      by fun_prop
    exact (continuous_const.mul ((hc j).comp hr)).measurable
  have hm' : Measurable (Function.uncurry H) := restrict_measurable hmeas hx hy
  have bound (x y : Plane) : ‖H x y‖ ≤ A*radialTail (dist x y) := by
    classical
    by_cases hxy : x ∈ X ∧ y ∈ Y
    · simp only [H,restrictKernel,if_pos hxy]
      exact kernel_tail hh hs.le hC hδ hm (hdec j) (sep x hxy.1 y hxy.2)
    · simp only [H,restrictKernel,if_neg hxy,norm_zero]
      unfold radialTail
      positivity
  have mass (x : Plane) (p : Plane → ℂ) (hp : Measurable p)
      (hbd : ∀ y, ‖p y‖ ≤ A*radialTail (dist x y)) :
      Integrable (fun y => ‖p y‖) ∧ (∫ y, ‖p y‖) ≤ A*W := by
    have hi := (wt x).1.const_mul A
    have h := hi.mono_nonneg hp.norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) (Filter.Eventually.of_forall hbd)
    refine ⟨h,(integral_mono h hi hbd).trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (wt x).2 ha.le
  have hrow (x : Plane) := mass x (H x)
    (hm'.comp (measurable_const.prodMk measurable_id)) (bound x)
  have hcol (y : Plane) := mass y (fun x => H x y)
    (hm'.comp (measurable_id.prodMk measurable_const))
    (fun x => by rw [dist_comm y x]; exact bound x y)
  have he := schur H f (mask X hx (D j h (mask Y hy f))) hs₀ hs₀.le hm'
    (Filter.Eventually.of_forall hrow) (Filter.Eventually.of_forall hcol)
    (restrict_formula (rep j h hh) hx hy f)
  rw [← sq,Real.sqrt_sq hs₀.le] at he
  refine he.trans_eq ?_
  unfold A
  ring

#print axioms kernel_tail
#print axioms convolution_local

end Helmholtz.Nontrapping.EscapeGraph
end
