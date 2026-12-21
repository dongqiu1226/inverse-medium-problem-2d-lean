import Helmholtz.P1S4Mean

/-! Lemma 4.2, lines 895–898, C. Extend the conjugated row
amplitude by zero from a compact ball, embed in L², and take
the inverse Fourier transform. This is real-linear and has norm
at most the square root of the area of the ball. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory FourierTransform
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Mean
open scoped ComplexConjugate Classical
namespace Helmholtz.P1S4Embed

abbrev Ball (r : ℝ) := closedBall (0:Plane) r

scoped instance (r : ℝ) : CompactSpace (Ball r) := isCompact_iff_compactSpace.mp
  (isCompact_closedBall _ _)

variable {r : ℝ}

def extend (v : C(↑(Ball r),ℂ)) (ξ : Plane) : ℂ :=
  if h : ξ ∈ Ball r then conj (v ⟨ξ,h⟩) else 0

theorem dominated (v : C(↑(Ball r),ℂ)) :
    MemLp (extend v) 2 volume := by
  have hm : Measurable (extend v) :=
    (show Measurable (fun ξ : Ball r => conj (v ξ)) by fun_prop).dite
      measurable_const measurableSet_closedBall
  refine (Lp.memLp (test 0 r)).const_mul (‖v‖:ℂ) |>.mono hm.aestronglyMeasurable ?_
  filter_upwards [P1S4Mean.value 0 r] with ξ hξ
  rw [hξ]
  by_cases h : ξ ∈ Ball r
  · rw [indicator_of_mem h,extend,dif_pos h]
    simpa using v.norm_coe_le_norm ⟨ξ,h⟩
  · rw [extend,dif_neg h,norm_zero]
    exact norm_nonneg _

def image (v : C(↑(Ball r),ℂ)) : State := (dominated v).toLp (extend v)

theorem image_ae (v : C(↑(Ball r),ℂ)) : ⇑(image v) =ᵐ[volume] extend v :=
  (dominated v).coeFn_toLp

theorem image_add (v w : C(↑(Ball r),ℂ)) : image (v+w) = image v + image w := by
  apply Lp.ext
  filter_upwards [image_ae (v+w),Lp.coeFn_add (image v) (image w),image_ae v,image_ae w]
    with x h₁ h₂ h₃ h₄
  rw [h₁,h₂,Pi.add_apply,h₃,h₄]
  by_cases h : x ∈ Ball r <;> simp [extend,h]

theorem image_smul (c : ℝ) (v : C(↑(Ball r),ℂ)) : image (c • v) = c • image v := by
  apply Lp.ext
  filter_upwards [image_ae (c • v),Lp.coeFn_smul c (image v),image_ae v]
    with x h₁ h₂ h₃
  rw [h₁,h₂,Pi.smul_apply,h₃]
  by_cases h : x ∈ Ball r <;> simp [extend,h,Complex.real_smul]

theorem image_norm (hr : 0 < r) (v : C(↑(Ball r),ℂ)) :
    ‖image v‖ ≤ (r*Real.sqrt unitArea)*‖v‖ := by
  have h : ‖image v‖ ≤ ‖‖v‖ • test 0 r‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [image_ae v,Lp.coeFn_smul ‖v‖ (test 0 r),P1S4Mean.value 0 r]
      with x h₁ h₂ h₃
    rw [h₁,h₂,Pi.smul_apply,h₃,norm_smul,Real.norm_of_nonneg (norm_nonneg _)]
    by_cases hx : x ∈ Ball r
    · rw [indicator_of_mem hx,extend,dif_pos hx,norm_one,mul_one]
      simpa using v.norm_coe_le_norm ⟨x,hx⟩
    · rw [extend,dif_neg hx,norm_zero]
      positivity
  apply h.trans_eq
  rw [norm_smul,Real.norm_of_nonneg (norm_nonneg _),norm_test 0 hr,area,
    Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq hr.le,mul_comm]

#print axioms dominated
#print axioms image_ae
#print axioms image_add
#print axioms image_smul
#print axioms image_norm
end Helmholtz.P1S4Embed
end
