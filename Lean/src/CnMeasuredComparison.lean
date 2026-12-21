import CnActualData

/-!
Lemma 2.3, lines 530–545. Pass from a single incident direction to the actual
product arclength norm. No uniformity of the far-field remainder in the incidence
angle is needed. In particular the Bochner integrals below cannot collapse to the
default value for a non-integrable field.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison


theorem integrate_columns {P Q : ℝ × ℝ → ℝ} {D : ℝ}
    (hP : Measurable P) (hQ : Integrable Q (ν.prod ν))
    (hp : ∀ z, 0 ≤ P z) (hq : ∀ z, 0 ≤ Q z)
    (hi : ∀ α, Integrable (fun β ↦ P (β,α)) ν)
    (hb : ∀ α, (∫ β, P (β,α) ∂ν) ≤ D*(∫ β, Q (β,α) ∂ν)) :
    Integrable P (ν.prod ν) ∧ (∫ z, P z ∂ν.prod ν) ≤ D*(∫ z, Q z ∂ν.prod ν) := by
  letI := finite_arc
  have eqP (z) : ‖P z‖ = P z := Real.norm_of_nonneg (hp z)
  have eqQ (z) : ‖Q z‖ = Q z := Real.norm_of_nonneg (hq z)
  have hj := ((integrable_prod_iff' hQ.aestronglyMeasurable).mp hQ).2
  simp_rw [eqQ] at hj
  have hm : StronglyMeasurable (fun α ↦ ∫ β, P (β,α) ∂ν) :=
    hP.stronglyMeasurable.integral_prod_left'
  have hn : Integrable (fun α ↦ ∫ β, P (β,α) ∂ν) ν := by
    apply (hj.const_mul D).mono' hm.aestronglyMeasurable
    filter_upwards with α
    rw [Real.norm_of_nonneg (integral_nonneg (fun β ↦ hp (β,α)))]
    exact hb α
  have ht : Integrable P (ν.prod ν) := by
    apply (integrable_prod_iff' hP.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall hi,?_⟩
    simp_rw [eqP]
    exact hn
  refine ⟨ht,?_⟩
  rw [integral_prod_symm _ ht,integral_prod_symm _ hQ,← integral_const_mul]
  exact integral_mono hn (hj.const_mul D) hb

variable {H : Profile} {k k₀ : ℝ} {F : Forward} {n m : Medium} {u v : TotalField}

theorem measured_square (h : Nicholson H) (d : Relations H) (ho : ExteriorModes H)
    (hP : CircleParseval) (hk₀ : 0 < k₀) (hk : k₀ ≤ k)
    (hn : ∀ x, 1 < ‖x‖ → n x = 1) (hm : ∀ x, 1 < ‖x‖ → m x = 1)
    (hu : Observes F n k u) (hv : Observes F m k v) :
    Integrable (fun z : ℝ × ℝ ↦ ‖F n k z.1 z.2-F m k z.1 z.2‖^2) (ν.prod ν) ∧
    (∫ z : ℝ × ℝ, ‖F n k z.1 z.2-F m k z.1 z.2‖^2 ∂ν.prod ν) ≤
      (16/lowerRate k₀) *
        (∫ z : ℝ × ℝ, ‖boundary k u z.1 z.2-boundary k v z.1 z.2‖^2 ∂ν.prod ν) := by
  refine integrate_columns ((hu.far_measurable.sub hv.far_measurable).norm.pow_const 2)
    (hu.near_square hv) (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _) ?_ ?_
  · intro α
    exact compact_arc (((hu.far_slice α).sub (hv.far_slice α)).norm.pow 2)
  · intro α
    simpa only [sectionMass,Pi.sub_apply,boundary] using incident_comparison h d ho hP hk₀ hk (hu.exterior hn α)
      (hv.exterior hm α) (hu.2 α).2 (hv.2 α).2

theorem measured_comparison (h : Nicholson H) (d : Relations H) (ho : ExteriorModes H)
    (hP : CircleParseval) (hk₀ : 0 < k₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℝ, k₀ ≤ k → ∀ (F : Forward) (n m : Medium) (u v : TotalField),
      (∀ x, 1 < ‖x‖ → n x = 1) → (∀ x, 1 < ‖x‖ → m x = 1) →
      Observes F n k u → Observes F m k v →
      error F n m k ≤ C*nearError k u v := by
  have hc := lowerRate_pos hk₀
  refine ⟨Real.sqrt (16/lowerRate k₀),by positivity,?_⟩
  intro k hk F n m u v hn hm hu hv
  have he := Real.sqrt_le_sqrt (measured_square h d ho hP hk₀ hk hn hm hu hv).2
  rw [Real.sqrt_mul (show 0 ≤ 16/lowerRate k₀ by positivity)] at he
  exact he

#print axioms integrate_columns
#print axioms measured_square
#print axioms measured_comparison

end Helmholtz.Direct.Comparison
end
