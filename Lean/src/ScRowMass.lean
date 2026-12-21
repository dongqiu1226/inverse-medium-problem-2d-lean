import ScWeightedPair

/-!
Lemma 4.7, line 1126. Apply the resolvent estimate to one
angular input at a time. Then sum over the basis to control
the Hilbert–Schmidt norm by the L² weight of q.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.AngularRows
open Helmholtz.Direct.Cut Helmholtz.Radial.Circle
open Helmholtz.Paper.SmoothRows
open ContinuousLinearMap


variable {e : ℕ → CircleL2} {r s : RowFamily} {A B : ℝ}

theorem column_integrable (hr : boundedRow r) (g : CircleL2) :
    Integrable (fun x ↦ ‖inner ℂ g (r x)‖^2) := by
  refine (hr.2.const_mul (‖g‖^2)).mono_nonneg
    ((aestronglyMeasurable_const.inner hr.1).norm.pow 2) ?_ ?_
  · exact Eventually.of_forall fun _ ↦ sq_nonneg _
  filter_upwards with x
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

def columnTransfer (r s : RowFamily) (A : ℝ) : Prop :=
  ∀ g : CircleL2, (∫ x, ‖inner ℂ g (s x)‖^2) ≤ A^2*(∫ x, ‖inner ℂ g (r x)‖^2)

def partialMass (e : ℕ → CircleL2) (p : Finset ℕ) (r : RowFamily) (x : Plane) :=
  ∑ i ∈ p, ‖inner ℂ (e i) (r x)‖^2

theorem partial_transfer (e : ℕ → CircleL2) (hr : boundedRow r) (hs : boundedRow s)
    (ht : columnTransfer r s A) (p : Finset ℕ) :
    Integrable (partialMass e p r) ∧ Integrable (partialMass e p s) ∧
    (∫ x, partialMass e p s x) ≤ A^2*(∫ x, partialMass e p r x) := by
  unfold partialMass
  induction p using Finset.induction_on with
  | empty => simp
  | insert i p hi ih =>
    obtain ⟨hr',hs',hb⟩ := ih
    have h1 := column_integrable hr (e i)
    have h2 := column_integrable hs (e i)
    simp only [Finset.sum_insert hi]
    refine ⟨h1.add hr',h2.add hs',?_⟩
    rw [integral_add h2 hs',integral_add h1 hr',mul_add]
    exact add_le_add (ht _) hb

theorem mass_transfer (he : circleBasis e) (hr : boundedRow r) (hs : boundedRow s)
    (ht : columnTransfer r s A) :
    (∫ x, ‖s x‖^2) ≤ A^2*(∫ x, ‖r x‖^2) := by
  let P := fun n ↦ partialMass e (Finset.range n)
  have hc : Tendsto (fun n ↦ ∫ x, P n s x) atTop (𝓝 (∫ x, ‖s x‖^2)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ ‖s x‖^2) ?_ ?_ hs.2 ?_
    · filter_upwards with n
      exact (partial_transfer e hr hs ht (Finset.range n)).2.1.aestronglyMeasurable
    · filter_upwards with n
      filter_upwards with x
      have h : 0 ≤ P n s x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rw [Real.norm_of_nonneg h]
      exact partial_bound he.1 _ _
    filter_upwards with x
    exact (he.1 _).tendsto_sum_nat
  apply le_of_tendsto hc
  filter_upwards with n
  obtain ⟨h1,_,h2⟩ := partial_transfer e hr hs ht (Finset.range n)
  exact h2.trans (mul_le_mul_of_nonneg_left
    (integral_mono h1 hr.2 (fun x ↦ partial_bound he.1 _ _)) (sq_nonneg _))

theorem weighted_transfer (he : circleBasis e) {q : Signal}
    (hr : AEStronglyMeasurable r volume) (hb : 0 ≤ B)
    (hrow : ∀ᵐ x ∂(volume : Measure Plane), ‖r x‖ ≤ B)
    (hs : boundedRow s) (ht : columnTransfer (multiplyRow q r) s A) :
    (∫ x, ‖s x‖^2) ≤ (A*(B*‖q‖))^2 := by
  obtain ⟨h1,h2⟩ := multiply_size hr hb hrow q
  rw [mul_pow]
  exact (mass_transfer he h1 hs ht).trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))

#print axioms column_integrable
#print axioms partial_transfer
#print axioms mass_transfer
#print axioms weighted_transfer

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
