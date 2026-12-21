import ScSignedSmooth

/-!
Section 4, lines 774–779, 843 and 1228. C. Quantitative
C¹ convergence, preservation of C^(1,α) and the common positive
lower bound. The signed mollifier is not positivity preserving,
so positivity is derived from uniform proximity.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Concentration.Virial
open scoped NNReal


variable {μ : Measure Plane} [IsProbabilityMeasure μ] {k n f : ScalarField}
variable {D B r α : ℝ}

def HolderGrad (n : ScalarField) (D α : ℝ) : Prop :=
  ∀ x y, ‖fderiv ℝ n x - fderiv ℝ n y‖ ≤ D*‖x-y‖^α

theorem average_near (hk : BaseKernel μ k) (hf : IsBoundedField f)
    {t : ℝ} (ht : |t| ≤ r) (x : Plane) {a : ℝ}
    (hb : ∀ z, ‖z-x‖ ≤ r → |f z - a| ≤ B) :
    |average k t f x - a| ≤ B := by
  rw [average_action hk hf,← Real.norm_eq_abs]
  have hc : Continuous (fun y => f (x+t • y)) :=
    hf.1.comp (continuous_const.add (show Continuous (fun y : Plane => t • y) from by fun_prop))
  refine (average_error (μ := μ) hc.aestronglyMeasurable ?_).2
  filter_upwards [hk.unit] with y hy
  rw [Real.norm_eq_abs]
  apply hb
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg t) hy).trans ht

theorem mix_near (hk : BaseKernel μ k) (hf : IsBoundedField f)
    (hr : 0 < r) (x : Plane) {a : ℝ} (hb : ∀ z, ‖z-x‖ ≤ r → |f z - a| ≤ B) :
    |mix (average k (r/2) f) (average k (-(r/2)) f)
      (average k r f) (average k (-r) f) x - a| ≤ 2*B := by
  unfold mix
  rw [show ∀ u : ℝ, u - a = u - comb a a a a by intro u; rw [comb_same],comb_sub]
  have h (t : ℝ) (ht : |t| ≤ r) := average_near hk hf ht x hb
  exact comb_bound (h (r/2) (by rw [abs_of_pos (by linarith)]; linarith))
    (h (-(r/2)) (by rw [abs_neg,abs_of_pos (by linarith)]; linarith))
    (h r (abs_of_pos hr).le) (h (-r) (by rw [abs_neg,abs_of_pos hr]))

theorem average_pair (hk : BaseKernel μ k) (hf : IsBoundedField f)
    (t : ℝ) (x z : Plane) (hb : ∀ y, |f (x+y) - f (z+y)| ≤ B) :
    |average k t f x - average k t f z| ≤ B := by
  have hi (u : Plane) : Integrable (fun y => f (u+t • y)) μ := by
    obtain ⟨hc,K,hK⟩ := hf
    have h := hc.comp (continuous_const.add
      (show Continuous (fun y : Plane => t • y) from by fun_prop) : Continuous (fun y : Plane => u+t • y))
    exact (integrable_const K).mono' h.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hK (u+t • y))
  rw [average_action hk hf,average_action hk hf,← integral_sub (hi x) (hi z),
    ← Real.norm_eq_abs]
  have he := (norm_integral_le_integral_norm (μ := μ)
    (fun y => f (x+t • y) - f (z+t • y))).trans
    (integral_mono_ae ((hi x).sub (hi z)).norm (integrable_const B)
      (Filter.Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hb (t • y)))
  simpa using he

theorem value_near (hk : BaseKernel μ k) (hn : FirstBound n D)
    (hr : 0 < r) (x : Plane) : |mollify μ r n x - n x| ≤ 2*(D*r) := by
  rw [mollify_rep hk hn]
  refine mix_near hk (first_bounded hn) hr x ?_
  intro z hz
  obtain ⟨t,_,he⟩ := taylor_segment (hn.cd.differentiable one_ne_zero) x (z-x)
  rw [show x + (z-x) = z by abel] at he
  rw [he,← Real.norm_eq_abs]
  exact ((fderiv ℝ n _).le_opNorm _).trans (mul_le_mul (hn.grad _) hz
    (norm_nonneg _) ((abs_nonneg _).trans (hn.bound x)))

theorem gradient_near (api : TestConvolution) (hk : BaseKernel μ k)
    (hn : FirstBound n D) (hg : HolderGrad n D α) (hα : 0 ≤ α) (hr : 0 < r)
    (x : Plane) :
    ‖fderiv ℝ (mollify μ r n) x - fderiv ℝ n x‖ ≤ 2*(D*r^α) := by
  have hD := (abs_nonneg _).trans (hn.bound x)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [ContinuousLinearMap.sub_apply,Real.norm_eq_abs]
  change |step (mollify μ r n) v x - step n v x| ≤ _
  rw [mollify_derivative api hk hn hr,mul_assoc]
  refine mix_near hk (step_first hn v) hr x ?_
  intro z hz
  unfold step
  rw [← ContinuousLinearMap.sub_apply,← Real.norm_eq_abs]
  refine (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right ((hg z x).trans ?_) (norm_nonneg _))
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hz hα) hD


theorem mollify_grad_bound (api : TestConvolution) (hk : BaseKernel μ k)
    (hn : FirstBound n D) (hr : 0 < r) (x : Plane) :
    ‖fderiv ℝ (mollify μ r n) x‖ ≤ 2*D := by
  have hD := (abs_nonneg _).trans (hn.bound x)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖step (mollify μ r n) v x‖ ≤ _
  rw [Real.norm_eq_abs,← sub_zero (step _ _ _),mollify_derivative api hk hn hr,mul_assoc]
  refine mix_near hk (step_first hn v) hr x ?_
  intro y _
  rw [sub_zero,step,← Real.norm_eq_abs]
  exact ((fderiv ℝ n y).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hn.grad y) (norm_nonneg _))

theorem mollify_holder (api : TestConvolution) (hk : BaseKernel μ k)
    (hn : FirstBound n D) (hg : HolderGrad n D α) (hr : 0 < r) :
    HolderGrad (mollify μ r n) (2*D) α := by
  intro x z
  have hD := (abs_nonneg _).trans (hn.bound x)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hb (y : Plane) : |step n v (x+y) - step n v (z+y)| ≤ D*‖x-z‖^α*‖v‖ := by
    have ht := hg (x+y) (z+y)
    rw [add_sub_add_right_eq_sub] at ht
    unfold step
    rw [← ContinuousLinearMap.sub_apply,← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  have h (t : ℝ) := average_pair hk (step_first hn v) t x z hb
  rw [ContinuousLinearMap.sub_apply,Real.norm_eq_abs]
  change |step (mollify μ r n) v x - step (mollify μ r n) v z| ≤ _
  rw [mollify_derivative api hk hn hr]
  unfold mix
  rw [comb_sub]
  exact (comb_bound (h (r/2)) (h (-(r/2))) (h r) (h (-r))).trans_eq (by ring)

theorem mollify_first_bound (api : TestConvolution) (hk : BaseKernel μ k)
    (hn : FirstBound n D) (hr : 0 < r) : FirstBound (mollify μ r n) (2*D) := by
  refine ⟨(mollify_smooth api hk hn hr).of_le (by simp),?_,
    mollify_grad_bound api hk hn hr⟩
  intro x
  rw [← sub_zero (mollify μ r n x),mollify_rep hk hn]
  exact mix_near hk (first_bounded hn) hr x (fun z _ => by
    rw [sub_zero]
    exact hn.bound z)

theorem mollify_positive (hk : BaseKernel μ k) (hn : FirstBound n D)
    {a : ℝ} (ha : 0 < a) (hl : ∀ x, a ≤ n x) (hr : 0 < r) (hs : 4*D*r ≤ a) :
    ∀ x, a/2 ≤ mollify μ r n x := by
  intro x
  linarith [(abs_le.mp (value_near hk hn hr x)).1,hl x]

theorem coefficient_first (hn : Coefficient n D) : FirstBound n D := by
  have hc : Continuous (fderiv ℝ n) :=
    (lipschitzWith_iff_norm_sub_le.mpr
      (show ∀ x y, ‖fderiv ℝ n x - fderiv ℝ n y‖ ≤
        ((⟨D,hn.cp.le⟩ : ℝ≥0) : ℝ) * ‖x-y‖ from hn.lip)).continuous
  exact ⟨contDiff_one_iff_fderiv.mpr ⟨hn.diff,hc⟩,
    fun x => by rw [abs_of_pos (hn.pos _)]; exact hn.upper x,hn.grad⟩

theorem coefficient_holder (hn : Coefficient n D) (ha : 0 ≤ α) (hb : α ≤ 1) :
    HolderGrad n (2*D) α := by
  intro x y
  have hD := hn.cp
  by_cases hz : x = y
  · rw [hz,sub_self,norm_zero]
    positivity
  rcases le_total ‖x-y‖ 1 with hs | hs
  · have ht := Real.rpow_le_rpow_of_exponent_ge
      (norm_pos_iff.mpr (sub_ne_zero.mpr hz)) hs hb
    rw [Real.rpow_one] at ht
    exact (hn.lip x y).trans (mul_le_mul (by linarith) ht (norm_nonneg _) (by positivity))
  · have ht := Real.one_le_rpow hs ha
    refine (norm_sub_le _ _).trans ?_
    nlinarith [hn.grad x,hn.grad y]

#print axioms average_near
#print axioms mix_near
#print axioms average_pair
#print axioms value_near
#print axioms gradient_near
#print axioms mollify_grad_bound
#print axioms mollify_holder
#print axioms mollify_first_bound
#print axioms mollify_positive
#print axioms coefficient_first
#print axioms coefficient_holder

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
