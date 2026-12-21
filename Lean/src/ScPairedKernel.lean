import ScKernels

/-!
Lemma 4.3, lines 907–945. Exact commutation of time integration
with fixed spatial testing on both sides. A product of two rows
uses the measure on the pair of spatial variables, possibly with
Dirac factors. The total absolute row masses control the loss.
No L² vector is evaluated at a point.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff


abbrev Pair := Plane × Plane

def pairKernel (ν : Measure Pair) (g : Pair → ℂ) (K : Kernel) (E : ℝ) :=
  ∫ p, g p * K E p.1 p.2 ∂ν

def testKernel (ν : Plane → Plane → Measure Pair)
    (g : Plane → Plane → Pair → ℂ) (K : Kernel) : Kernel :=
  fun E x y => pairKernel (ν x y) (g x y) K E

def oscillation (h : ℝ) («ω» : ℝ → ℝ) (E t : ℝ) :=
  Complex.exp (((t*E/h:ℝ):ℂ)*Complex.I) * («ω» t : ℂ)

theorem oscillation_norm (h : ℝ) («ω» : ℝ → ℝ) (E t : ℝ) :
    ‖oscillation h «ω» E t‖ = |«ω» t| := by
  rw [oscillation,norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs]
  simp

variable {ν : Measure Pair} [SFinite ν] {g : Pair → ℂ} {«ω» : ℝ → ℝ}
variable {W S : Kernel} {L h E : ℝ}

theorem pair_time_integrable (hg : Integrable g ν) (hm : Measurable g)
    (hw : Integrable «ω») (hω : Measurable «ω»)
    (hc : Measurable (fun p : ℝ × Pair => W p.1 p.2.1 p.2.2))
    (hb : ∀ᵐ p ∂ν, ∀ t : ℝ, «ω» t ≠ 0 → ‖W t p.1 p.2‖ ≤ L)
    (h E : ℝ) :
    Integrable (fun p : ℝ × Pair => oscillation h «ω» E p.1 *
      (g p.2 * W p.1 p.2.1 p.2.2)) (volume.prod ν) := by
  let F := fun p : ℝ × Pair => oscillation h «ω» E p.1 * (g p.2 * W p.1 p.2.1 p.2.2)
  have hf : StronglyMeasurable F := by
    apply Measurable.stronglyMeasurable
    have hs : Measurable (oscillation h «ω» E) := by
      unfold oscillation
      fun_prop
    exact (hs.comp measurable_fst).mul ((hm.comp measurable_snd).mul hc)
  have hfp (p : Pair) : Measurable (fun t : ℝ => F (t,p)) :=
    hf.measurable.comp (measurable_id.prodMk measurable_const)
  have bound (p : Pair) (hp : ∀ t, «ω» t ≠ 0 → ‖W t p.1 p.2‖ ≤ L)
      (t : ℝ) : ‖F (t,p)‖ ≤ ‖«ω» t‖ * (‖g p‖ * L) := by
    change ‖oscillation h «ω» E t * (g p * W t p.1 p.2)‖ ≤ _
    rw [norm_mul,oscillation_norm,norm_mul,Real.norm_eq_abs]
    by_cases hx : «ω» t = 0
    · simp [hx]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hp t hx) (norm_nonneg _)) (abs_nonneg _)
  have hfi (p : Pair) (hp : ∀ t, «ω» t ≠ 0 → ‖W t p.1 p.2‖ ≤ L) :
      Integrable (fun t => F (t,p)) :=
    (hw.norm.mul_const (‖g p‖*L)).mono' (hfp p).aestronglyMeasurable
      (Filter.Eventually.of_forall (bound p hp))
  refine (integrable_prod_iff' hf.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [hb] with p hp
    exact hfi p hp
  · have hi := (hg.norm.mul_const L).const_mul (∫ t, ‖«ω» t‖)
    refine hi.mono_nonneg
      (hf.norm.integral_prod_left' (μ := volume)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
    filter_upwards [hb] with p hp
    have ht := integral_mono (hfi p hp).norm (hw.norm.mul_const (‖g p‖*L)) (bound p hp)
    rw [integral_mul_const] at ht
    exact ht


theorem time_pair_swap (hg : Integrable g ν) (hm : Measurable g)
    (hw : Integrable «ω») (hω : Measurable «ω»)
    (hc : Measurable (fun p : ℝ × Pair => W p.1 p.2.1 p.2.2))
    (hb : ∀ᵐ p ∂ν, ∀ t : ℝ, «ω» t ≠ 0 → ‖W t p.1 p.2‖ ≤ L) (h E : ℝ) :
    Integrable (fun p => g p * timeKernel h «ω» W E p.1 p.2) ν ∧
    (∫ p, g p * timeKernel h «ω» W E p.1 p.2 ∂ν) =
      ((2*Real.pi*h:ℝ):ℂ)⁻¹ * ∫ t, oscillation h «ω» E t * pairKernel ν g W t := by
  let F := fun (t : ℝ) (p : Pair) =>
    oscillation h «ω» E t * (g p * W t p.1 p.2)
  have hi : Integrable (Function.uncurry F) (volume.prod ν) :=
    pair_time_integrable hg hm hw hω hc hb h E
  let c := ((2*Real.pi*h:ℝ):ℂ)⁻¹
  have he : (fun p : Pair => g p * timeKernel h «ω» W E p.1 p.2) =
      fun p => c * ∫ t, F t p := by
    funext p
    change g p * (c * ∫ t, oscillation h «ω» E t * W t p.1 p.2) = _
    rw [mul_left_comm,← integral_const_mul]
    congr 1
    apply integral_congr_ae
    filter_upwards with t
    exact mul_left_comm _ _ _
  rw [he]
  refine ⟨hi.integral_prod_right.const_mul c,?_⟩
  rw [integral_const_mul,← integral_integral_swap hi]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  rw [pairKernel,← integral_const_mul]


theorem compressed_time (ν : Plane → Plane → Measure Pair)
    (g : Plane → Plane → Pair → ℂ) (x y : Plane)
    [SFinite (ν x y)] (hg : Integrable (g x y) (ν x y)) (hm : Measurable (g x y))
    (hw : Integrable «ω») (hω : Measurable «ω»)
    (hc : Measurable (fun p : ℝ × Pair => W p.1 p.2.1 p.2.2))
    (hb : ∀ᵐ p ∂(ν x y), ∀ t : ℝ, «ω» t ≠ 0 → ‖W t p.1 p.2‖ ≤ L)
    (hS : Integrable (fun p => g x y p * S E p.1 p.2) (ν x y))
    {χ : ℝ → ℝ} {K C M : ℝ} (hK : (∫ p, ‖g x y p‖ ∂(ν x y)) ≤ K)
    (hC : 0 ≤ C) (hh : 0 < h)
    (herr : ∀ᵐ p ∂(ν x y), ‖(χ E:ℂ)*S E p.1 p.2 -
      timeKernel h «ω» W E p.1 p.2‖ ≤ C*h^M) :
    ‖(χ E:ℂ) * testKernel ν g S E x y - timeKernel h «ω» (testKernel ν g W) E x y‖ ≤
      K*C*h^M := by
  obtain ⟨hi,he⟩ := time_pair_swap hg hm hw hω hc hb h E
  change ‖(χ E:ℂ)*(∫ p, g x y p * S E p.1 p.2 ∂(ν x y)) -
    ((2*Real.pi*h:ℝ):ℂ)⁻¹ * ∫ t, oscillation h «ω» E t * pairKernel (ν x y) (g x y) W t‖ ≤ _
  rw [← he,← integral_const_mul,← integral_sub (hS.const_mul (χ E:ℂ)) hi]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_ae ((hS.const_mul (χ E:ℂ)).sub hi).norm
    (hg.norm.mul_const (C*h^M)) ?_).trans ?_
  · filter_upwards [herr] with p hp
    change ‖(χ E:ℂ) * (g x y p * S E p.1 p.2) -
      g x y p * timeKernel h «ω» W E p.1 p.2‖ ≤ _
    rw [mul_left_comm,← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_left hp (norm_nonneg _)
  · rw [integral_mul_const,mul_assoc]
    exact mul_le_mul_of_nonneg_right hK (by positivity)

theorem compressed_mass {σ τ : Measure Plane} [SFinite σ] [SFinite τ]
    {a b : Plane → ℂ} (ha : Integrable a σ) (hb : Integrable b τ)
    {A B : ℝ} (hA : (∫ u, ‖a u‖ ∂σ) ≤ A) (hB : (∫ v, ‖b v‖ ∂τ) ≤ B) :
    Integrable (fun p : Pair => a p.1 * conj (b p.2)) (σ.prod τ) ∧
    (∫ p : Pair, ‖a p.1 * conj (b p.2)‖ ∂(σ.prod τ)) ≤ A*B := by
  have hc : Integrable (fun v => conj (b v)) τ := by
    refine hb.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hb.aestronglyMeasurable) ?_
    filter_upwards with v
    exact le_of_eq (Complex.norm_conj (b v))
  have hi := ha.mul_prod hc
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi.norm]
  simp only [norm_mul,Complex.norm_conj,integral_const_mul,integral_mul_const]
  exact mul_le_mul hA hB (integral_nonneg (fun _ => norm_nonneg _))
    ((integral_nonneg (fun _ => norm_nonneg _)).trans hA)

#print axioms oscillation_norm
#print axioms pair_time_integrable
#print axioms time_pair_swap
#print axioms compressed_time
#print axioms compressed_mass

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
