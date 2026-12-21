import NextA2TraceProduct

/-! A uniform vertical Fourier majorant. Compact support in a
rotated plane supplies the same weight for every horizontal coordinate.
Two vertical derivatives then control the vertical frequency square. -/
noncomputable section
open Set Filter MeasureTheory FourierTransform
open scoped Topology Real ContDiff ComplexConjugate
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Trace

variable {f : Fn}

theorem slice_majorant (hf : test f) (O : Frame) :
    ∃ b : ℝ → ℝ, Integrable b ∧ ∀ x y, (1+x^2)*‖slice O f x y‖ ≤ b y := by
  let g := fun p : Plane => (1+‖p‖^2)^2*‖f p‖
  have hc : Continuous g := by
    have ht := hf.1.continuous
    exact (show Continuous (fun p : Plane => (1+‖p‖^2)^2) by fun_prop).mul ht.norm
  obtain ⟨M,hM⟩ := hf.2.isCompact.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨fun y => |M| * decay y,decay_integrable.const_mul _,?_⟩
  intro x y
  have hu (p : Plane) : g p ≤ |M| := by
    by_cases hp : p ∈ tsupport f
    · exact (le_abs_self _).trans ((hM p hp).trans (le_abs_self _))
    simp [g,image_eq_zero_of_notMem_tsupport hp]
  have he := hu (point O x y)
  rw [show g (point O x y) = (1+(x^2+y^2))^2*‖f (point O x y)‖ by
    simp only [g,point_norm]] at he
  change _ ≤ |M| * decay y
  rw [slice,Complex.norm_real,decay,← div_eq_mul_inv,le_div_iff₀ (by positivity),
    mul_right_comm]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) he
  rw [sq (1+(x^2+y^2))]
  exact mul_le_mul (by linarith [sq_nonneg y]) (by linarith [sq_nonneg x])
    (by positivity) (by positivity)

theorem vertical_regularity (hf : test f) (O : Frame) :
    Continuous (Function.uncurry (vertical O f)) ∧
      ∃ C : ℝ, ∀ x η, (1+x^2)*‖vertical O f x η‖ ≤ C := by
  obtain ⟨b,hi,hb⟩ := slice_majorant hf O
  let A := fun (p : ℝ × ℝ) (y : ℝ) => character (y*p.2)*slice O f p.1 y
  have he (p : ℝ × ℝ) (y : ℝ) :
      (1+p.1^2)*‖A p y‖ ≤ b y := by
    simp only [A,norm_mul,char_norm,one_mul]
    exact hb _ _
  constructor
  · have h₁ (p : ℝ × ℝ) : Continuous (A p) := by
      apply Continuous.mul _ (slice_reg hf O p.1).1
      unfold character
      fun_prop
    have h₂ (y : ℝ) : Continuous (fun p => A p y) := by
      have hc := hf.1.continuous
      have h₀ : Continuous (fun p : ℝ × ℝ => character (y*p.2)) := by
        unfold character
        fun_prop
      have h₃ : Continuous (fun p : ℝ × ℝ => point O p.1 y) := by
        clear * - O y
        unfold point pair
        fun_prop
      exact h₀.mul (Complex.continuous_ofReal.comp (hc.comp h₃))
    apply continuous_iff_continuousAt.mpr
    intro p
    change Tendsto (fun q => ∫ y, A q y) (𝓝 p) (𝓝 (∫ y, A p y))
    refine tendsto_integral_filter_of_dominated_convergence b
      (Eventually.of_forall fun q => (h₁ q).aestronglyMeasurable) ?_ hi
      (Eventually.of_forall fun y => (h₂ y).tendsto p)
    exact Eventually.of_forall fun q => Eventually.of_forall fun y =>
      (le_mul_of_one_le_left (norm_nonneg _) (by linarith [sq_nonneg q.1] :
        1 ≤ 1+q.1^2)).trans (he q y)
  refine ⟨∫ y, b y,?_⟩
  intro x η
  change (1+x^2)*‖∫ y, A (x,η) y‖ ≤ _
  rw [← Real.norm_of_nonneg (show 0 ≤ 1+x^2 by positivity),← norm_smul,
    ← integral_smul]
  apply norm_integral_le_of_norm_le hi
  filter_upwards with y
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  exact he (x,η) y

theorem slice_hasDeriv (hf : test f) (O : Frame) (x y : ℝ) :
    HasDerivAt (slice O f x) (slice O (route (O (basis 1)) f) x y) y := by
  have ha : HasDerivAt (fun t => pair x t) (basis 1) y := by
    simpa only [pair,one_smul] using
      ((hasDerivAt_id' y).smul_const (basis 1)).const_add (x • basis 0)
  have hb : HasDerivAt (point O x) (O (basis 1)) y :=
    O.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt y ha
  have hd := (hf.1.differentiable (by simp) (point O x y)).hasFDerivAt.comp_hasDerivAt y hb
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hd

theorem vertical_frequency (hf : test f) (O : Frame) (x η : ℝ) :
    |η| * ‖vertical O f x η‖ ≤ ‖vertical O (route (O (basis 1)) f) x η‖ := by
  have hd := slice_hasDeriv hf O x
  have he : deriv (slice O f x) = slice O (route (O (basis 1)) f) x :=
    funext fun y => (hd y).deriv
  have hi := (slice_reg (test_route hf (O (basis 1))) O x).2
  simp only [vertical,trace_transform]
  rw [← he] at hi ⊢
  rw [Real.fourier_deriv (slice_reg hf O x).2 (fun y => (hd y).differentiableAt) hi]
  simp only [smul_eq_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  norm_num
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (abs_nonneg _)
    (by linarith [Real.two_le_pi])) (norm_nonneg _)

theorem partial_rule : PartialSchwartz := by
  intro f hf O
  let v := O (basis 1)
  have hg := test_route hf v
  obtain ⟨hc,C,hC⟩ := vertical_regularity hf O
  obtain ⟨D,hD⟩ := (vertical_regularity (test_route hg v) O).2
  refine ⟨hc,|C|+|D|+1,by positivity,?_⟩
  intro x η
  have hs : η^2 * ‖vertical O f x η‖ ≤ ‖vertical O (route v (route v f)) x η‖ := by
    rw [← sq_abs, sq,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (vertical_frequency hf O x η)
      (abs_nonneg _)).trans (vertical_frequency hg O x η)
  have hl := (mul_le_mul_of_nonneg_left hs (show 0 ≤ 1+x^2 by positivity)).trans (hD x η)
  linarith only [hC x η,hl,le_abs_self C,le_abs_self D]

end Helmholtz.Concentration.Shortening.Rounding.Trace
end
