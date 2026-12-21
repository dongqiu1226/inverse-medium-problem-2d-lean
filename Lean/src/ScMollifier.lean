import ScMedia

/-!
Section 4, lines 772–787. C. The base probability is supported in
the unit disk. Taking the two dilates at 1/2 and 1 with weights
4/3 and -1/3, and symmetrising, cancels degrees one, two and
three. The coefficient approximation below only uses the unit
support. Smoothness of the density is needed separately for the
higher derivative bounds, not for these error estimates.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Concentration.Virial


def central (f : Plane → ℝ) (x d : Plane) :=
  (f (x + d) + f (x - d)) / 2

def stencil (f : Plane → ℝ) (x d : Plane) :=
  (4 * central f x ((1/2 : ℝ) • d) - central f x d) / 3

def mollify (μ : Measure Plane) (r : ℝ) (f : Plane → ℝ) (x : Plane) :=
  ∫ y, stencil f x (r • y) ∂μ

theorem stencil_constant {f : Plane → ℝ} {x d : Plane} {c : ℝ}
    (ha : f (x + d) = c) (hb : f (x - d) = c)
    (he : f (x + (1/2 : ℝ) • d) = c) (hf : f (x - (1/2 : ℝ) • d) = c) :
    stencil f x d = c := by
  rw [stencil,central,central,ha,hb,he,hf]
  ring

theorem stencil_moments {f : Plane → ℝ} {x d : Plane} {b c e : ℝ}
    (h : ∀ t : ℝ, f (x + t • d) = f x + b*t + c*t^2 + e*t^3) :
    stencil f x d = f x := by
  have h₁ := h 1
  have h₂ := h (-1)
  have h₃ := h (-(1/2))
  rw [one_smul] at h₁
  rw [neg_smul,one_smul,← sub_eq_add_neg] at h₂
  rw [neg_smul,← sub_eq_add_neg] at h₃
  rw [stencil,central,central,h,h₁,h₂,h₃]
  ring

theorem stencil_continuous {f : Plane → ℝ} (hf : Continuous f) (x : Plane) (r : ℝ) :
    Continuous (fun y : Plane => stencil f x (r • y)) := by
  unfold stencil central
  fun_prop

variable {μ : Measure Plane} [IsProbabilityMeasure μ]

theorem mollify_moments {f : Plane → ℝ} (x : Plane) (r : ℝ)
    (h : ∀ d : Plane, ∃ b c e : ℝ, ∀ t : ℝ,
      f (x + t • d) = f x + b*t + c*t^2 + e*t^3) :
    mollify μ r f x = f x := by
  have he : ∀ y : Plane, stencil f x (r • y) = f x := by
    intro y
    obtain ⟨b,c,e,hq⟩ := h (r • y)
    exact stencil_moments hq
  simp [mollify,he]

theorem mollify_exterior (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1)
    {n : Plane → ℝ} {r R : ℝ} (hr : 0 ≤ r) (hn : ∀ z, R < ‖z‖ → n z = 1)
    {x : Plane} (hx : R + r < ‖x‖) : mollify μ r n x = 1 := by
  have local_one {d : Plane} (hd : ‖d‖ ≤ r) :
      n (x + d) = 1 ∧ n (x - d) = 1 := by
    constructor
    · apply hn
      linarith [norm_add_le (x + d) (-d),show ‖x + d + -d‖ = ‖x‖ by simp,norm_neg d]
    · apply hn
      linarith [norm_add_le (x - d) d,show ‖x - d + d‖ = ‖x‖ by simp]
  have he : (fun y => stencil n x (r • y)) =ᵐ[μ] fun _ => (1:ℝ) := by
    filter_upwards [hμ] with y hy
    have hd : ‖r • y‖ ≤ r := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
      exact mul_le_of_le_one_right hr hy
    have hh : ‖(1/2:ℝ) • (r • y)‖ ≤ r := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
      linarith
    exact stencil_constant (local_one hd).1 (local_one hd).2
      (local_one hh).1 (local_one hh).2
  rw [mollify,integral_congr_ae he]
  simp

variable {n : Plane → ℝ} {C r : ℝ}

/-- A consequence of the one-dimensional MVT on the exact
line segment. The linear term is kept until after subtraction. -/
theorem taylor_segment (hn : Differentiable ℝ n) (x d : Plane) :
    ∃ t ∈ Ioo (0:ℝ) 1, n (x + d) - n x = fderiv ℝ n (x + t • d) d := by
  let g : ℝ → ℝ := fun t => n (x + t • d)
  have hd (t : ℝ) : HasDerivAt g (fderiv ℝ n (x + t • d) d) t := by
    have h : HasDerivAt (fun s : ℝ => x + s • d) d t := by
      simpa using (((hasDerivAt_id' t).smul_const d).const_add x)
    exact (hn (x + t • d)).hasFDerivAt.comp_hasDerivAt t h
  obtain ⟨t,ht,hg⟩ := exists_deriv_eq_slope g zero_lt_one
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
  rw [(hd t).deriv] at hg
  exact ⟨t,ht,by simpa [g,slope_def_field] using hg.symm⟩


theorem taylor_remainder (hn : Coefficient n C) (x d : Plane) :
    |n (x + d) - n x - fderiv ℝ n x d| ≤ C * ‖d‖^2 := by
  obtain ⟨t,ht,he⟩ := taylor_segment hn.diff x d
  have hl := hn.lip (x + t • d) x
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht.1] at hl
  rw [he,← ContinuousLinearMap.sub_apply,← Real.norm_eq_abs]
  refine (ContinuousLinearMap.le_opNorm _ d).trans ?_
  rw [sq,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg d)
  exact hl.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (norm_nonneg d) ht.2.le) hn.cp.le)

theorem central_error (hn : Coefficient n C) (x d : Plane) :
    |central n x d - n x| ≤ C * ‖d‖^2 := by
  obtain ⟨ha,hb⟩ := abs_le.mp (taylor_remainder hn x d)
  have h := taylor_remainder hn x (-d)
  rw [← sub_eq_add_neg,map_neg,norm_neg] at h
  obtain ⟨hc,hd⟩ := abs_le.mp h
  unfold central
  apply abs_le.mpr
  constructor <;> linarith

theorem stencil_error (hn : Coefficient n C) (x d : Plane) :
    |stencil n x d - n x| ≤ C * ‖d‖^2 := by
  obtain ⟨ha,hb⟩ := abs_le.mp (central_error hn x d)
  have h := central_error hn x ((1/2:ℝ) • d)
  rw [norm_smul, Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at h
  obtain ⟨hc,hd⟩ := abs_le.mp h
  have hpos := mul_nonneg hn.cp.le (sq_nonneg ‖d‖)
  unfold stencil
  apply abs_le.mpr
  constructor <;> linarith

theorem average_error {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : Plane → E} {x : E} {B : ℝ}
    (hf : AEStronglyMeasurable f μ) (hb : ∀ᵐ y ∂μ, ‖f y - x‖ ≤ B) :
    Integrable f μ ∧ ‖(∫ y, f y ∂μ) - x‖ ≤ B := by
  have hi : Integrable (fun y => f y - x) μ :=
    (integrable_const B).mono' (hf.sub aestronglyMeasurable_const) hb
  have hi' : Integrable f μ := by
    simpa only [Pi.add_def,sub_add_cancel] using hi.add (integrable_const x)
  have h := (norm_integral_le_integral_norm (fun y => f y - x) (μ := μ)).trans
    (integral_mono_ae hi.norm (integrable_const B) hb)
  rw [integral_sub hi' (integrable_const x)] at h
  exact ⟨hi',by simpa using h⟩

/-- Manuscript line 782. The bound uses a uniform C¹,¹ norm. -/
theorem mollify_sup (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1) (hn : Coefficient n C)
    (hr : 0 ≤ r) (x : Plane) :
    |mollify μ r n x - n x| ≤ C * r^2 := by
  rw [← Real.norm_eq_abs]
  apply (average_error (stencil_continuous hn.diff.continuous x r).aestronglyMeasurable
    (x := n x) (μ := μ) (B := C*r^2) ?_).2
  filter_upwards [hμ] with y hy
  have hd : ‖r • y‖ ≤ r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
    exact mul_le_of_le_one_right hr hy
  rw [Real.norm_eq_abs]
  exact (stencil_error hn x _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 2) hn.cp.le)

theorem mollify_sup_scale (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1) (hn : Coefficient n C)
    {h : ℝ} (hh : 0 < h) (x : Plane) :
    |mollify μ (h ^ (39/40 : ℝ)) n x - n x| ≤ C * h ^ (39/20:ℝ) := by
  have he : (h ^ (39/40 : ℝ))^2 = h ^ (39/20:ℝ) := by
    calc
      _ = (h ^ (39/40:ℝ)) ^ ((2:ℕ):ℝ) := (Real.rpow_natCast _ _).symm
      _ = _ := by rw [← Real.rpow_mul hh.le]; norm_num
  rw [← he]
  exact mollify_sup hμ hn (by positivity) x

#print axioms stencil_constant
#print axioms stencil_moments
#print axioms stencil_continuous
#print axioms mollify_moments
#print axioms mollify_exterior
#print axioms taylor_segment
#print axioms taylor_remainder
#print axioms central_error
#print axioms stencil_error
#print axioms average_error
#print axioms mollify_sup
#print axioms mollify_sup_scale

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
