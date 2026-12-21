import NextB2Joint

/-! The zeroth and both first endpoint derivatives of an affine
ray with a smooth extension of its weight through grazing. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder.Variation
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
set_option maxHeartbeats 2500000

variable {f : Plane → ℝ} {M U V C : ℝ} {X Y : Cylinder}

def leg (X : Cylinder) (j : PartE) (p : Point) : JetRowE :=
  ⟨X.P p,shape X.W j p,match j with
  | .value => 0
  | .left => X.W p • shape X.P .left p
  | .right => X.W p • shape X.P .right p⟩

def sample (X : Cylinder) (f : Plane → ℝ) := primitive (X.integrand f) 1

theorem leg_apply (X : Cylinder) (hf : ContDiff ℝ 1 f) (j : PartE) (p : Point) :
    shape (X.integrand f) j p = (leg X j p).apply f := by
  have hd := (X.density.differentiable one_ne_zero p).hasFDerivAt.mul
    ((hf.differentiable one_ne_zero (X.P p)).hasFDerivAt.comp p
      (X.position.differentiable one_ne_zero p).hasFDerivAt)
  cases j
  · simp [leg,shape,JetRowE.apply,Cylinder.integrand]
  all_goals
    rw [shape,Cylinder.integrand,hd.fderiv]
    simp only [leg,JetRowE.apply,shape,map_smul,smul_eq_mul]
    rw [add_comm (fderiv ℝ X.W p _ * f (X.P p)),mul_comm (fderiv ℝ X.W p _)] <;> rfl

theorem integrand_smooth (X : Cylinder) (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (X.integrand f) := X.density.mul (hf.comp X.position)

theorem sample_reg (X : Cylinder) (hf : ContDiff ℝ 1 f) :
    firstRegular (sample X f) := smooth_first (time_regular (integrand_smooth X hf) 1)

theorem leg_cont (X : Cylinder) (hf : ContDiff ℝ 1 f) (j : PartE) (z : EndsE) :
    Continuous (fun t => (leg X j (z,t)).apply f) := by
  simp_rw [← leg_apply X hf]
  exact (shape_cont (integrand_smooth X hf) j).comp (continuous_const.prodMk continuous_id)

theorem sample_shape (X : Cylinder) (hf : ContDiff ℝ 1 f) (j : PartE) (z : EndsE) :
    j.op (sample X f) z.1 z.2 = ∫ t in (0:ℝ)..1, (leg X j (z,t)).apply f := by
  rw [sample,primitive_shape (integrand_smooth X hf) j z zero_le_one]
  simp_rw [leg_apply X hf]

structure Bounded (X : Cylinder) (M : ℝ) : Prop where
  one : 1 ≤ M
  weight : ∀ z t, t ∈ Icc (0:ℝ) 1 → ∀ j, |shape X.W j (z,t)| ≤ M
  position : ∀ z t, t ∈ Icc (0:ℝ) 1 → ∀ j, j ≠ .value → ‖shape X.P j (z,t)‖ ≤ M

structure Shift (X Y : Cylinder) (M U V : ℝ) : Prop where
  left : Bounded X M
  right : Bounded Y M
  move : ∀ z t, t ∈ Icc (0:ℝ) 1 → ‖X.P (z,t)-Y.P (z,t)‖ ≤ M*U
  weight : ∀ z t, t ∈ Icc (0:ℝ) 1 → ∀ j, |shape X.W j (z,t)-shape Y.W j (z,t)| ≤ M*V
  position : ∀ z t, t ∈ Icc (0:ℝ) 1 → ∀ j, j ≠ .value →
    ‖shape X.P j (z,t)-shape Y.P j (z,t)‖ ≤ M*V

theorem Bounded.size (h : Bounded X M) (j : PartE) (z : EndsE) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) : ‖(leg X j (z,t)).z‖ ≤ M^2 := by
  have hv : |X.W (z,t)| ≤ M := h.weight z t ht .value
  have hm := zero_le_one.trans h.one
  cases j
  · simpa [leg] using sq_nonneg M
  all_goals
    simp only [leg,norm_smul,Real.norm_eq_abs,sq]
    exact mul_le_mul hv (h.position _ _ ht _ (by intro he; cases he)) (norm_nonneg _) hm

theorem Shift.smul (h : Shift X Y M U V) (hv : 0 ≤ V) (j : PartE) (z : EndsE) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) :
    ‖(leg X j (z,t)).z - (leg Y j (z,t)).z‖ ≤ 2*M^2*V := by
  have hm := zero_le_one.trans h.left.one
  have h₀ : |X.W (z,t)-Y.W (z,t)| ≤ M*V := h.weight z t ht .value
  have h₁ : |Y.W (z,t)| ≤ M := h.right.weight z t ht .value
  have haux (i : PartE) (hi : i ≠ .value) :
      ‖X.W (z,t) • shape X.P i (z,t) - Y.W (z,t) • shape Y.P i (z,t)‖ ≤ 2*M^2*V := by
    rw [show X.W (z,t) • shape X.P i (z,t) - Y.W (z,t) • shape Y.P i (z,t) =
      (X.W (z,t)-Y.W (z,t)) • shape X.P i (z,t) +
        Y.W (z,t) • (shape X.P i (z,t)-shape Y.P i (z,t)) by module]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (add_le_add (mul_le_mul h₀ (h.left.position _ _ ht i hi) (norm_nonneg _) (by positivity))
      (mul_le_mul h₁ (h.position _ _ ht i hi) (norm_nonneg _) hm)).trans_eq (by ring)
  cases j
  · simp [leg]; positivity
  · exact haux .left (by intro he; cases he)
  exact haux .right (by intro he; cases he)

theorem Shift.rows (h : Shift X Y M U V) (hu : 0 ≤ U) (hv : 0 ≤ V) (hc : 2*M^2 ≤ C)
    (j : PartE) (z : EndsE) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    RowDriftE C U V (leg X j (z,t)) (leg Y j (z,t)) := by
  have h₁ : M ≤ C := by nlinarith [h.left.one]
  have h₂ : M^2 ≤ C := by nlinarith [sq_nonneg M]
  exact ⟨(h.right.weight _ _ ht j).trans h₁,(h.right.size j z ht).trans h₂,
    (h.move _ _ ht).trans (mul_le_mul_of_nonneg_right h₁ hu),
    (h.weight _ _ ht j).trans (mul_le_mul_of_nonneg_right h₁ hv),
    (h.smul hv j z ht).trans (mul_le_mul_of_nonneg_right hc hv)⟩

end Helmholtz.Simple.Upper.HalfOrder.Variation
end
