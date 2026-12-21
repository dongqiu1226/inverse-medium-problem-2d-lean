import CoStationaryTests

/-! Lemma 5.7, lines 1891–1912. One uniform constant for both error
forms. It precedes the frequency, the profile multiplier, the kernels,
both test inputs and the essential bound. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ENNReal ComplexConjugate
namespace Helmholtz.Paper.Stationary
open Helmholtz.Concentration
open Helmholtz.Concentration.LocalResolvent (rowCap absForm absolute_estimate)
open Helmholtz.Paper.Schur

theorem stationary_schur {R : ℝ} (hr : 1 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℝ, 1 ≤ k → ∀ A : ℝ, 0 ≤ A →
      ∀ E : PairX → ℝ, Measurable E →
        dominated R E (fun q ↦ A * Schur.err k (gapRadius q)) →
        (∀ v : Lp ℝ 2 (volume : Measure Plane),
          finiteForm R E v v ∧ |pairing (interior R) E v v| ≤ A*C/k * ‖v‖^2) ∧
        (∀ (g : Scalar) (v : Lp ℝ 2 (volume : Measure Plane)) (M : ℝ),
          Continuous g → HasCompactSupport g →
          (∀ᵐ x ∂(volume : Measure Plane), |v x| ≤ M) →
          finiteForm R E g v ∧ |pairing (interior R) E g v| ≤ A*C/k*M*(∫ x, |g x|)) := by
  obtain ⟨C,hc,h⟩ := radial_schur hr
  refine ⟨C,hc,?_⟩
  intro k hk A ha E hm he
  have hk' : 0 < k := by linarith
  let W := fun q : PairX ↦ A * err k (gapRadius q)
  have hw : Measurable W := measurable_const.mul ((err_measurable k).comp gap_measurable)
  have hp (q : PairX) : 0 ≤ W q :=
    mul_nonneg ha (err_nonneg hk'.le (gap_nonneg _))
  have hswap (q : PairX) : W q.swap = W q := by
    change A * err k ‖q.2-q.1‖ = A * err k ‖q.1-q.2‖
    rw [norm_sub_rev]
  have hd : 0 ≤ A*C/k := by positivity
  have hs : rowCap (interior R) W (A*C/k) := by
    filter_upwards [disk_ae R] with x hx
    obtain ⟨hi,hb,_⟩ := h k hk x hx
    refine ⟨(show Integrable _ (interior R) from hi).const_mul A,?_⟩
    change (∫ y in ball (0:Plane) R, A * err k ‖x-y‖) ≤ A*C/k
    rw [integral_const_mul,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hb ha
  exact ⟨quadratic_rows hw hp hd hs hswap hm he,bounded_rows hw hp hd hs hm he⟩

#print axioms stationary_schur
end Helmholtz.Paper.Stationary
end
