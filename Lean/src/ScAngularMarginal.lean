import ScTensorDual

/-!
Lemma 4.7. Bessel's inequality for finite angular marginals
is proved inside the actual L² tensor space. No Hilbert–Schmidt
bound on a perturbed product is assumed.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.AngularRows
open Helmholtz.Direct.Cut Helmholtz.Radial.Circle
open Helmholtz.Paper.SmoothRows
open ContinuousLinearMap


def circleBasis (e : ℕ → CircleL2) : Prop :=
  Parseval e ∧ ∀ i j : ℕ, inner ℂ (e i) (e j) = if i = j then (1:ℂ) else 0

variable {e : ℕ → CircleL2} {r : RowFamily} {A : ℝ}

theorem marginal_bessel (he : circleBasis e) (rev : Bool) (z : TwoAngles)
    (s : Finset ℕ) : ∑ i ∈ s, ‖tensorDual rev z (e i)‖^2 ≤ ‖z‖^2 := by
  let u := fun i ↦ tensorDual rev z (e i)
  let v := fun i ↦ orderedTensor rev (e i) (u i)
  let w := ∑ i ∈ s, v i
  have hw (i : ℕ) (hi : i ∈ s) : inner ℂ w (v i) = inner ℂ (u i) (u i) := by
    unfold w v
    rw [sum_inner]
    simp [ordered_inner,he.2,hi]
  have heq : inner ℂ w w = inner ℂ z w := by
    change inner ℂ w (∑ i ∈ s, v i) = inner ℂ z (∑ i ∈ s, v i)
    rw [inner_sum,inner_sum]
    apply Finset.sum_congr rfl
    intro i hi
    exact (hw i hi).trans (tensor_duality rev z (e i) (u i))
  have hn : ‖w‖ ≤ ‖z‖ := by
    have h := norm_inner_le_norm (𝕜 := ℂ) z w
    have hself : ‖inner ℂ w w‖ = ‖w‖^2 := by rw [inner_self_eq_norm_sq_to_K]; simp
    rw [← heq,hself,sq] at h
    rcases (norm_nonneg w).eq_or_lt with hz | hp
    · rw [← hz]
      exact norm_nonneg _
    exact le_of_mul_le_mul_right h hp
  have hs : ‖w‖^2 = ∑ i ∈ s, ‖u i‖^2 := by
    have he' : inner ℂ w w = ∑ i ∈ s, inner ℂ (u i) (u i) := by
      change inner ℂ w (∑ i ∈ s, v i) = _
      rw [inner_sum]
      exact Finset.sum_congr rfl hw
    simpa only [map_sum, inner_self_eq_norm_sq] using
      congrArg (RCLike.re : ℂ →+ ℝ) he'
  exact hs.ge.trans (pow_le_pow_left₀ (norm_nonneg _) hn 2)

theorem marginal_coefficient (rev : Bool) (z : TwoAngles) (f g : CircleL2) :
    ‖inner ℂ g (tensorDual rev z f)‖ = ‖inner ℂ (tensorDual (!rev) z g) f‖ := by
  rw [norm_inner_symm,tensor_duality,tensor_duality,change_slot rev]

theorem finite_marginal (he : circleBasis e) (hc : ColumnBound r A)
    (rev : Bool) (z : TwoAngles) (s : Finset ℕ) :
    Integrable (fun x ↦ ∑ i ∈ s, ‖inner ℂ (e i) (tensorDual rev z (r x))‖^2) ∧
    (∫ x, ∑ i ∈ s, ‖inner ℂ (e i) (tensorDual rev z (r x))‖^2) ≤ A^2*‖z‖^2 := by
  simp only [marginal_coefficient rev]
  let v := fun i ↦ tensorDual (!rev) z (e i)
  have aux (p : Finset ℕ) :
      Integrable (fun x ↦ ∑ i ∈ p, ‖inner ℂ (v i) (r x)‖^2) ∧
      (∫ x, ∑ i ∈ p, ‖inner ℂ (v i) (r x)‖^2) ≤ A^2*∑ i ∈ p, ‖v i‖^2 := by
    induction p using Finset.induction_on with
    | empty => simp
    | insert i p hi ih =>
      simp only [Finset.sum_insert hi]
      obtain ⟨hi',hb⟩ := hc (v i)
      refine ⟨hi'.add ih.1,?_⟩
      rw [integral_add hi' ih.1,mul_add]
      exact add_le_add hb ih.2
  exact ⟨(aux s).1,(aux s).2.trans
    (mul_le_mul_of_nonneg_left (marginal_bessel he (!rev) z s) (sq_nonneg _))⟩


theorem marginal_contraction (he : circleBasis e) (hr : boundedRow r)
    (hc : ColumnBound r A) (rev : Bool) (z : TwoAngles) :
    Integrable (fun x ↦ ‖tensorDual rev z (r x)‖^2) ∧
    (∫ x, ‖tensorDual rev z (r x)‖^2) ≤ A^2 * ‖z‖^2 := by
  have hH : Integrable (fun x ↦ ‖tensorDual rev z (r x)‖^2) := by
    refine (hr.2.const_mul (‖z‖^2)).mono_nonneg
      (((tensor_dual_continuous rev z).comp_aestronglyMeasurable hr.1).norm.pow 2) ?_ ?_
    · filter_upwards with x
      exact sq_nonneg _
    · filter_upwards with x
      simpa only [mul_pow] using
        pow_le_pow_left₀ (norm_nonneg _) (tensor_dual_bound rev z (r x)) 2
  refine ⟨hH, ?_⟩
  let W := fun (n : ℕ) (x : Plane) ↦
    ∑ i ∈ Finset.range n, ‖inner ℂ (e i) (tensorDual rev z (r x))‖^2
  have ht : Tendsto (fun n : ℕ ↦ ∫ x, W n x) atTop
      (𝓝 (∫ x, ‖tensorDual rev z (r x)‖^2)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ ‖tensorDual rev z (r x)‖^2) ?_ ?_ hH ?_
    · filter_upwards with n
      exact (finite_marginal he hc rev z (Finset.range n)).1.aestronglyMeasurable
    · filter_upwards with n
      filter_upwards with x
      have hn : 0 ≤ W n x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rw [Real.norm_of_nonneg hn]
      exact partial_bound he.1 _ _
    · filter_upwards with x
      exact (he.1 _).tendsto_sum_nat
  apply le_of_tendsto ht
  filter_upwards with n
  exact (finite_marginal he hc rev z (Finset.range n)).2

#print axioms marginal_bessel
#print axioms marginal_coefficient
#print axioms finite_marginal
#print axioms marginal_contraction

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
