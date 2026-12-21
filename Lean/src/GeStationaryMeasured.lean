import GeStationaryFields

/-!
Lemma 5.7, lines 1721–1729. Classification C.
Boundedness of both optical field kernels on the same physical disk.
Only k ≥ 1 is used for the first correction.
-/

noncomputable section
namespace Helmholtz.Paper.Stationary
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real ComplexConjugate

variable {F : Optics} {R A k : ℝ}

theorem Optics.Regular.field_meas (h : F.Regular R A) (k : ℝ) (σ : Bool) :
    Measurable (Function.uncurry (F.field R k σ)) := by
  have h₀ : Measurable (fun p : Plane × ℝ ↦ F.travel p.1 p.2) := h.2.1
  have h₁ : Measurable (fun p : Plane × ℝ ↦ F.fromBoundary p.1 p.2) := h.2.2.1
  have h₂ : Measurable (fun p : Plane × ℝ ↦ F.correction p.1 p.2) := h.2.2.2.1
  have h₃ : Measurable (fun p : Plane × ℝ ↦ F.cosine p.1 p.2) := h.2.2.2.2.1
  have hs : MeasurableSet {p : Plane × ℝ | p.1 ∈ ball (0:Plane) R} :=
    measurable_fst measurableSet_ball
  unfold Function.uncurry Optics.field
  apply Measurable.ite hs _ measurable_const
  cases σ <;> simp only [Optics.amplitude,Optics.next,Bool.false_eq_true,if_false,if_true,wkb,wave,Optics.base]
    <;> fun_prop

theorem Optics.Regular.field_bound (h : F.Regular R A) (hk : 1 ≤ k) (σ : Bool) :
    BoundedProbe (F.field R k σ) (2*jetCost A) := by
  have hp := zero_lt_one.trans_le hk
  have hA := zero_lt_one.trans_le (h.1.trans (jetCost_ge h.1))
  refine ⟨h.field_meas k σ,?_⟩
  intro x s
  rw [Optics.field]
  split_ifs with hx
  · obtain ⟨ha,hb⟩ := h.jet hx σ
    have he := correction_size hp (F.travel x s) (F.amplitude σ x s) (F.next σ x s)
    refine (norm_le_norm_sub_add _ (leading k (F.travel x s) (F.amplitude σ x s))).trans ?_
    rw [he,leading,norm_mul,wave_norm,one_mul,Complex.norm_real,two_mul]
    refine add_le_add ?_ (ha.value s)
    simpa only [Real.norm_eq_abs] using (div_le_self (norm_nonneg (F.next σ x s)) hk).trans
      (hb.value s)
  · simp [hA.le]

#print axioms Optics.Regular.field_meas
#print axioms Optics.Regular.field_bound
end Helmholtz.Paper.Stationary
end
