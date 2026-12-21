import WFC3Quadratic
import WFC3Dyadic
import WFC3Uniform
import WFC3Gram
import WFC3Average

/-! TeX 2191–2203. Uniform H^(5/2) smallness of the actual planar lens.
The Gram constant is independent of the number P of scales, the width w
and the index. The angular Fourier weight is not replaced by an equivalent
norm in the conclusion. -/
noncomputable section
open Filter MeasureTheory Set Helmholtz.Data
open scoped Real FourierTransform ContDiff
namespace Helmholtz.Instability.Strip

theorem sheet_integrable (freq : ℝ) {v : ℝ} (hv : 0 < v) (hu : v ≤ 1) :
    Integrable (sheet freq v) := by
  have hx : Continuous (fun z : Plane => z 0) :=
    (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).continuous
  have hy : Continuous (fun z : Plane => z 1) :=
    (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).continuous
  have hc : Continuous (sheet freq v) := Complex.continuous_ofReal.comp
    ((lensHorizontal.continuous.comp hx).mul ((smooth_term freq v).continuous.comp hy))
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Plane) 3)
  intro z hz
  have h₀ : |z 0| < 1/3 := by
    by_contra! h
    have he : lensHorizontal (z 0) = 0 := by
      apply lensHorizontal.zero_of_le_dist
      rw [dist_zero_right,Real.norm_eq_abs]
      exact h
    exact hz (by simp [sheet,he])
  have h₁ : |z 1| < 2 := by
    by_contra! h
    exact hz (by simp [sheet,term_vanish freq hv (show 2*v ≤ |z 1| by linarith)])
  rw [Metric.mem_closedBall,dist_zero_right]
  have hs : ‖z‖^2 ≤ (1/3:ℝ)^2 + 2^2 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs,Real.norm_eq_abs]
    exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) h₀.le 2)
      (pow_le_pow_left₀ (abs_nonneg _) h₁.le 2)
  nlinarith

theorem sheet_decay (freq : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ v : ℝ, 0 < v → v ≤ 1 → verticalDecay D v (sheet freq v) := by
  obtain ⟨D,hD,h⟩ := uniform_decay (sheet_joint freq) (sheet_support freq) 8
  refine ⟨D,hD,fun v hv hu ξ => ?_⟩
  have he : ∀ z : Plane, sheet freq v (compress v z) = (v:ℂ)^2 * unitSheet freq v z :=
    fun z => (congrArg (sheet freq v) (compress_apply v z)).trans (sheet_rescale freq hv.ne' z)
  rw [compress_fourier hv he,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hv.le,
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h v ⟨hv.le,hu⟩ _) (by positivity)

theorem width_ratio {w : ℝ} (hw : 0 < w) {i j : ℕ} (hij : i ≤ j) :
    (width w (j+1) / width w (i+1))^3 = (1/8:ℝ)^(j-i) := by
  have he : width w (j+1) / width w (i+1) = (1/2:ℝ)^(j-i) := by
    unfold width
    rw [show j+1 = (i+1)+(j-i) by omega,pow_add,div_pow,one_pow]
    field_simp
  rw [he,← pow_mul,mul_comm, pow_mul]
  norm_num

theorem lens_as_sum (freq w : ℝ) (P : ℕ) :
    (fun z : Plane => (lens freq w P z : ℂ)) =
      (P : ℝ)⁻¹ • (∑ j ∈ Finset.range P, sheet freq (width w (j+1))) := by
  funext z
  rw [Pi.smul_apply,Finset.sum_apply,Complex.real_smul]
  simp only [sheet,lens,average,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_inv,
    Complex.ofReal_sum,← Finset.mul_sum]
  ring

theorem lens_H52 (freq : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℝ, 0 < w → w ≤ 1 → ∀ P : ℕ, 0 < P →
      ∃ u : HSpace, h52rep (fun z => (lens freq w P z : ℂ)) u ∧ ‖u‖^2 ≤ C/P := by
  obtain ⟨D,hD,h⟩ := sheet_decay freq
  let C := gramFactor D * ∫ ξ : Plane, sheetTail ξ
  have hn : 0 ≤ C := mul_nonneg (by unfold gramFactor; positivity)
    (integral_nonneg sheetTail_nonneg)
  refine ⟨(9/7)*C,by positivity,fun w hw hw' P hp => ?_⟩
  let s (j : ℕ) := width w (j+1)
  let f (j : ℕ) := sheet freq (s j)
  have hs (j : ℕ) : 0 < s j := (width_bounds hw _).1
  have hu (j : ℕ) : s j ≤ 1 := (width_bounds hw _).2.trans hw'
  have hd (j : ℕ) : verticalDecay D (s j) (f j) := h _ (hs j) (hu j)
  have hi (j : ℕ) : Integrable (f j) := sheet_integrable freq (hs j) (hu j)
  have hm (j : ℕ) := sheet_mem (hs j) (hu j) (hi j) (hd j)
  rw [lens_as_sum]
  refine h52_average hn hi hm ?_ P hp
  intro i j hij
  exact (sheet_gram (hs i) (hu i) (hd i) (hd j) (hm i) (hm j)).trans_eq
    (congrArg (C * ·) (width_ratio hw hij))

theorem tiny_lens (freq : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1/8 ∧ ∀ᶠ P : ℕ in atTop, 0 < P ∧
      ∃ u : HSpace, h52rep (fun z => (lens freq w P z : ℂ)) u ∧
        ‖u‖ < ε/4 ∧ ∀ z, |lens freq w P z| ≤ ε/4 ∧ ‖fderiv ℝ (lens freq w P) z‖ ≤ ε/4 := by
  obtain ⟨C,hC,h⟩ := lens_H52 freq
  obtain ⟨w,hw,hw',hs⟩ := lens_small freq (show 0 < ε/4 by positivity)
  obtain ⟨k,hk⟩ := exists_nat_gt (C / (ε/4)^2)
  refine ⟨w,hw,hw',?_⟩
  filter_upwards [eventually_ge_atTop k,eventually_gt_atTop 0] with P hP hp
  obtain ⟨u,hu,hb⟩ := h w hw (by linarith) P hp
  have h₁ : C / (ε/4)^2 < P := hk.trans_le (Nat.cast_le.mpr hP)
  have h₂ : C / P < (ε/4)^2 := by
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ (by positivity)).mp h₁
  refine ⟨hp,u,hu,?_,hs P hp⟩
  nlinarith [norm_nonneg u]

#print axioms sheet_integrable
#print axioms sheet_decay
#print axioms width_ratio
#print axioms lens_as_sum
#print axioms lens_H52
#print axioms tiny_lens
end Helmholtz.Instability.Strip
end
