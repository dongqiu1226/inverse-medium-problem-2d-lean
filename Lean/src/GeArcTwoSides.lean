import GeArcSmall

/-!
Lemma 5.6, lines 1803–1841. Classification C.
Reflection reduces the real integral to two positive half intervals.
The derivative of the reflected function changes sign exactly once.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

def sym (b : ℝ) := Icc (-b) b
def flip (f : Scalar) := fun x ↦ f (-x)
def negFlip (g : Scalar) := fun x ↦ -g (-x)

variable {f g h : Scalar} {b θ d ρ M κ : ℝ}

theorem part_right (hb : 0 ≤ b) : Icc 0 b ⊆ sym b :=
  Icc_subset_Icc (neg_nonpos.mpr hb) le_rfl

theorem part_left {x : ℝ} (hx : x ∈ Icc (0:ℝ) b) : -x ∈ sym b :=
  ⟨neg_le_neg hx.2,(neg_nonpos.mpr hx.1).trans (hx.1.trans hx.2)⟩

theorem reflected (hf : Twice f g h (-b) b) :
    Twice (flip f) (negFlip g) (flip h) 0 b := by
  have h₁ (x : ℝ) (hx : x ∈ Icc 0 b) : HasDerivAt (flip f) (negFlip g x) x := by
    have hu := (hf.1.1 _ (part_left hx)).comp x (hasDerivAt_id' x).neg
    simpa [flip,negFlip,Function.comp_def] using! hu
  have h₂ (x : ℝ) (hx : x ∈ Icc 0 b) : HasDerivAt (negFlip g) (flip h x) x := by
    have hu := ((hf.2.1 _ (part_left hx)).comp x (hasDerivAt_id' x).neg).neg
    simpa [flip,negFlip,Function.comp_def] using! hu
  have hc : ContinuousOn (flip h) (Icc (0:ℝ) b) :=
    hf.2.2.comp continuous_neg.continuousOn (fun _ hx ↦ part_left hx)
  exact ⟨⟨h₁,fun _ hx ↦ (h₂ _ hx).continuousAt.continuousWithinAt⟩,h₂,hc⟩

theorem oscillation_split (hb : 0 ≤ b) (hc : ContinuousOn f (sym b)) (κ : ℝ) :
    osc κ (-b) b f = osc κ 0 b (flip f) + osc κ 0 b f := by
  rw [arc_join (neg_nonpos.mpr hb) hb κ hc]
  have he (x : ℝ) : quad κ (-x) = quad κ x := by simp [quad]
  have h := intervalIntegral.integral_comp_neg (fun x ↦ quad κ x * (f x:ℂ))
    (a := (0:ℝ)) (b := b)
  simp only [he,neg_zero] at h
  exact congrArg (fun z ↦ z + osc κ 0 b f) h.symm

theorem flip_at {x : ℝ}
    (hf : |f (-x)| ≤ M*x^2 ∧ |g (-x)| ≤ M*x ∧ |h (-x)| ≤ M) :
    quadratic (flip f) (negFlip g) (flip h) x M := by
  simp only [quadratic,flip,negFlip,abs_neg]
  exact hf

theorem scale_norm_add {a c : ℂ} {K E : ℝ} (hk : 0 ≤ K)
    (ha : K*‖a‖ ≤ E) (hc : K*‖c‖ ≤ E) :
    K*‖a+c‖ ≤ 2*E :=
  (mul_le_mul_of_nonneg_left (norm_add_le a c) hk).trans
    (by rw [mul_add,two_mul]; exact add_le_add ha hc)

#print axioms part_right
#print axioms part_left
#print axioms reflected
#print axioms oscillation_split
#print axioms flip_at
#print axioms scale_norm_add
end Helmholtz.Simple.FiniteMorse.RealArc
end
