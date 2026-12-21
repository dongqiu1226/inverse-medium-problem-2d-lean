import ScMollifierSobolev

/-!
Section 4, lines 772–779. B input is the ordinary smooth
compact-kernel convolution theorem and its single derivative
identity for an arbitrary nonzero signed translation radius.
The iterated bounds and the signed stencil are derived later.
The C¹ derivative transfer to the bounded datum is proved here.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Metric


abbrev ScalarField := Plane → ℝ

def step (f : ScalarField) (v : Plane) : ScalarField := fun x => fderiv ℝ f x v

def along (f : ScalarField) : List Plane → ScalarField
  | [] => f
  | v::vs => step (along f vs) v

def average (k : ScalarField) (r : ℝ) (f : ScalarField) (x : Plane) : ℝ :=
  ∫ y, k y * f (x + r • y)

def IsTest (k : ScalarField) : Prop := ContDiff ℝ ∞ k ∧ HasCompactSupport k

def IsBoundedField (f : ScalarField) : Prop :=
  Continuous f ∧ ∃ C : ℝ, ∀ x, |f x| ≤ C

/-- Classical convolution with a test function. No estimates, no
choice of scale and no regularity beyond continuity of the datum. -/
def TestConvolution : Prop :=
  ∀ k : ScalarField, IsTest k → ∀ f : ScalarField, IsBoundedField f →
    ∀ r : ℝ, r ≠ 0 →
      ContDiff ℝ ∞ (average k r f) ∧
      ∀ v x : Plane, step (average k r f) v x = (-1/r) * average (step k v) r f x

/-- A nonnegative smooth probability, tested against bounded
continuous functions. No cancellation properties are assumed. -/
structure BaseKernel (μ : Measure Plane) (k : ScalarField) : Prop where
  test : IsTest k
  nn : ∀ y, 0 ≤ k y
  supp : tsupport k ⊆ ball (0:Plane) 1
  unit : ∀ᵐ y ∂μ, ‖y‖ ≤ 1
  action : ∀ f : ScalarField, IsBoundedField f → (∫ y, f y ∂μ) = ∫ y, k y * f y

structure FirstBound (n : ScalarField) (D : ℝ) : Prop where
  cd : ContDiff ℝ 1 n
  bound : ∀ x, |n x| ≤ D
  grad : ∀ x, ‖fderiv ℝ n x‖ ≤ D

variable {μ : Measure Plane} [IsProbabilityMeasure μ]
variable {k f n : ScalarField} {D : ℝ}

theorem step_test (hk : IsTest k) (v : Plane) : IsTest (step k v) := by
  constructor
  · have h : ContDiff ℝ ∞ (fderiv ℝ k) := hk.1.fderiv_right (by simp)
    exact h.clm_apply contDiff_const
  · exact hk.2.fderiv_apply (𝕜 := ℝ) v

theorem along_test (hk : IsTest k) (vs : List Plane) : IsTest (along k vs) := by
  induction vs with
  | nil => exact hk
  | cons v vs ih => exact step_test ih v

theorem step_first (hn : FirstBound n D) (v : Plane) : IsBoundedField (step n v) := by
  exact ⟨(hn.cd.continuous_fderiv one_ne_zero).clm_apply continuous_const,
    D*‖v‖,fun x => by
      rw [step,← Real.norm_eq_abs]
      exact ((fderiv ℝ n x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hn.grad x) (norm_nonneg _))⟩

theorem first_bounded (hn : FirstBound n D) : IsBoundedField n :=
  ⟨hn.cd.continuous,D,hn.bound⟩

theorem average_action (hk : BaseKernel μ k) (hf : IsBoundedField f) (r : ℝ) (x : Plane) :
    average k r f x = ∫ y, f (x + r • y) ∂μ := by
  apply (hk.action (fun y => f (x + r • y)) ?_).symm
  obtain ⟨hc,M,hm⟩ := hf
  exact ⟨hc.comp (continuous_const.add (show Continuous (fun y : Plane => r • y) from by fun_prop)),
    M,fun _ => hm _⟩

theorem average_le (hk : IsTest k) (hf : Continuous f) {B : ℝ}
    (hb : ∀ x, |f x| ≤ B) (r : ℝ) (x : Plane) :
    |average k r f x| ≤ (∫ y, |k y|) * B := by
  have hi : Integrable (fun y => |k y|) := by
    simpa [Real.norm_eq_abs] using (hk.1.continuous.integrable_of_hasCompactSupport hk.2).norm
  have hc : Continuous (fun y => k y * f (x+r • y)) :=
    hk.1.continuous.mul (hf.comp (continuous_const.add (show Continuous (fun y : Plane => r • y) from by fun_prop)))
  have hm (y : Plane) : ‖k y * f (x+r • y)‖ ≤ |k y| * B := by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)
  have ht := (hi.mul_const B).mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall hm)
  rw [average,← Real.norm_eq_abs,← integral_mul_const]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono ht.norm (hi.mul_const B) hm)


theorem derivative_on_datum (api : TestConvolution)
    (hk : BaseKernel μ k) (hn : FirstBound n D)
    {r : ℝ} (hr : r ≠ 0) (v x : Plane) :
    step (average k r n) v x = average k r (step n v) x := by
  let F := fun (t : ℝ) (y : Plane) => n (x + t • v + r • y)
  let G := fun (t : ℝ) (y : Plane) => step n v (x + t • v + r • y)
  have hcont (t : ℝ) : Continuous (F t) := hn.cd.continuous.comp
    (continuous_const.add (show Continuous (fun y : Plane => r • y) from by fun_prop))
  obtain ⟨hs,B,hb⟩ := step_first hn v
  have hF : ∀ᶠ t in 𝓝 (0:ℝ), AEStronglyMeasurable (F t) μ :=
    Filter.Eventually.of_forall fun t => (hcont t).aestronglyMeasurable
  have hi : Integrable (F 0) μ := (integrable_const D).mono' (hcont 0).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => by simpa only [F,zero_smul,add_zero,Real.norm_eq_abs] using hn.bound (x + r • y))
  have hG : AEStronglyMeasurable (G 0) μ := (hs.comp
    (continuous_const.add (show Continuous (fun y : Plane => r • y) from by fun_prop))).aestronglyMeasurable
  have hd (y : Plane) (t : ℝ) (_ : t ∈ Set.univ) :
      HasDerivAt (fun s => F s y) (G t y) t := by
    have h : HasDerivAt (fun s : ℝ => x + s • v + r • y) v t := by
      simpa using ((((hasDerivAt_id' t).smul_const v).const_add x).add_const (r • y))
    exact ((hn.cd.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t h
  have hb' (y : Plane) (t : ℝ) (_ : t ∈ Set.univ) : ‖G t y‖ ≤ B := by
    rw [Real.norm_eq_abs]
    exact hb _
  obtain ⟨_,hder⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (show Set.univ ∈ 𝓝 (0:ℝ) from Filter.univ_mem) hF hi hG
    (Filter.Eventually.of_forall hb') (integrable_const B) (Filter.Eventually.of_forall hd)
  have he : (fun t => ∫ y, F t y ∂μ) = fun t => average k r n (x + t • v) := by
    funext t
    exact (average_action hk (first_bounded hn) _ _).symm
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have hcv := (api _ hk.test _ (first_bounded hn) r hr).1
  have hder' := ((hcv.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt 0 hline
  rw [he] at hder
  rw [average_action hk (step_first hn v)]
  simpa only [G,step,zero_smul,add_zero] using hder'.unique hder

theorem repeated_shift (api : TestConvolution) (hk : IsTest k)
    (hf : IsBoundedField f) {r : ℝ} (hr : r ≠ 0) (vs : List Plane) :
    along (average k r f) vs =
      fun x => (-1/r)^vs.length * average (along k vs) r f x := by
  induction vs with
  | nil => simp [along]
  | cons v vs ih =>
    rw [along,ih,along,List.length_cons]
    have hs := along_test hk vs
    obtain ⟨hc,he⟩ := api _ hs f hf r hr
    funext x
    have hd := ((hc.differentiable (by simp)) x).hasFDerivAt.const_mul
      ((-1/r)^vs.length)
    change fderiv ℝ (fun y => (-1/r)^vs.length * average (along k vs) r f y) x v = _
    rw [hd.fderiv]
    change (-1/r)^vs.length * step (average (along k vs) r f) v x = _
    rw [he,pow_succ]
    ring

theorem along_average (api : TestConvolution)
    (hk : BaseKernel μ k) (hn : FirstBound n D)
    {r : ℝ} (hr : r ≠ 0) (v : Plane) (vs : List Plane) (x : Plane) :
    |along (step (average k r n) v) vs x| ≤
      |r|⁻¹^vs.length * ((∫ y, |along k vs y|) * (D * ‖v‖)) := by
  have ha : step (average k r n) v = average k r (step n v) :=
    funext (derivative_on_datum api hk hn hr v)
  rw [ha,repeated_shift api hk.test (step_first hn v) hr,
    abs_mul,abs_pow,abs_div,abs_neg,abs_one,one_div]
  refine mul_le_mul_of_nonneg_left (average_le (along_test hk.test vs)
    (step_first hn v).1 ?_ _ _) (by positivity)
  intro z
  rw [step,← Real.norm_eq_abs]
  exact ((fderiv ℝ n z).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hn.grad z) (norm_nonneg _))

#print axioms step_test
#print axioms along_test
#print axioms step_first
#print axioms first_bounded
#print axioms average_action
#print axioms average_le
#print axioms derivative_on_datum
#print axioms repeated_shift
#print axioms along_average

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
