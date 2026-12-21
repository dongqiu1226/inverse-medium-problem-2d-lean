import CircularParseval

/-!
Lemma 5.1. The double angle estimate with explicit internal-mode tails.
No summability loss from counting modes in an expanding rectangle.
-/
noncomputable section
namespace Helmholtz.Simple.CircularData
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real
open Helmholtz.Simple.PhaseLift
open scoped ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def quadraticSum (A : ℤ → E) := ∑' i, sourceEnergy A i
def highSum (N : ℕ) (A : ℤ → E) := ∑' i, high N A i

theorem quadratic_summable {A : ℤ → E} (h : Summable (fun i => ‖A i‖)) :
    Summable (sourceEnergy A) := by
  refine (h.mul_left (absSum A)).of_nonneg_of_le (fun i => sq_nonneg _) ?_
  intro i
  have he : ‖A i‖ ≤ absSum A := h.le_tsum i (fun _ _ => norm_nonneg _)
  rw [sourceEnergy,pow_two]
  exact mul_le_mul_of_nonneg_right he (norm_nonneg _)

theorem high_summable {A : ℤ → E} (h : Summable (fun i => ‖A i‖)) (N : ℕ) :
    Summable (high N A) := by
  refine (quadratic_summable h).of_nonneg_of_le (high_nonneg N A) ?_
  intro i
  unfold high
  split
  · exact sq_nonneg _
  · exact le_rfl

theorem high_estimate {A : ℤ → E} (h : Summable (fun i => ‖A i‖)) {N : ℕ}
    {D ρ : ℝ} (hd : 0 ≤ D) (hρ : 0 ≤ ρ) (hr : ρ ≤ 1)
    (ht : ∀ i : ℤ, N < i.natAbs → ‖A i‖ ≤ D * ρ^i.natAbs) :
    highSum N A ≤ D * ρ^N * absSum A := by
  unfold highSum absSum
  rw [← tsum_mul_left]
  refine (high_summable h N).tsum_le_tsum ?_ (h.mul_left _)
  intro i
  unfold high sourceEnergy
  split
  · positivity
  · rename_i hh
    have hi := lt_of_not_ge hh
    have hl := (ht i hi).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hρ hr hi.le) hd)
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right hl (norm_nonneg _)

theorem tail_rectangle {A : ℤ → E} (hs : Summable (fun i => ‖A i‖))
    (I : Finset ℤ) (N : ℕ) :
    (∑ i ∈ I, ∑ j ∈ I,
      (high N A i * sourceEnergy A j + sourceEnergy A i * high N A j)) ≤
      2 * quadraticSum A * highSum N A := by
  have h₁ := (quadratic_summable hs).sum_le_tsum I (fun _ _ => sq_nonneg _)
  have h₂ := (high_summable hs N).sum_le_tsum I (fun i _ => high_nonneg N A i)
  have hi : 0 ≤ ∑ j ∈ I, high N A j := Finset.sum_nonneg (fun i _ => high_nonneg N A i)
  have hq : 0 ≤ quadraticSum A := tsum_nonneg (fun _ => sq_nonneg _)
  have hprod : (∑ i ∈ I, sourceEnergy A i) * (∑ i ∈ I, high N A i) ≤
      quadraticSum A * highSum N A := mul_le_mul h₁ h₂ hi hq
  simp_rw [Finset.sum_add_distrib,← Finset.mul_sum]
  rw [← Finset.sum_mul,← Finset.sum_mul]
  linarith only [hprod]

theorem comparison_block (B : Response E) {V : ℤ → E} {H : ℤ → ℂ} {p g f : ℝ → E}
    (hp : Expansion p (pointMode H V))
    (hg : Expansion g (planeMode (-Complex.I) V))
    (hf : Expansion f (planeMode Complex.I V))
    {k C : ℝ} (hk : 0 < k) {N : ℕ} (hL : ∀ i : ℤ, i.natAbs ≤ N → k*‖H i‖^2 ≤ C)
    (I : Finset ℤ) :
    k * block I (measurement B p p 1) ≤
      lowBound C * block I (measurement B g f (farPrefactor k)) +
      k * responseBound B * (2 * quadraticSum (pointMode H V) * highSum N (pointMode H V)) := by
  let a := pointMode H V
  let Eij := fun i j => high N a i * sourceEnergy a j + sourceEnergy a i * high N a j
  have h : (∑ i ∈ I, ∑ j ∈ I, k * entrySq (measurement B p p 1) i j) ≤
      ∑ i ∈ I, ∑ j ∈ I,
        (lowBound C * entrySq (measurement B g f (farPrefactor k)) i j +
          k * responseBound B * Eij i j) :=
    Finset.sum_le_sum (fun i _ =>
      Finset.sum_le_sum (fun j _ => mixed_entry B hp hg hf hk hL i j))
  simp_rw [Finset.sum_add_distrib,← Finset.mul_sum] at h
  unfold block
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (tail_rectangle hp.2.1 I N) (by unfold responseBound; positivity)))

theorem comparison_continuous (B : Response E)
    {V : ℤ → E} {H : ℤ → ℂ} {p g f : ℝ → E}
    (hp : Expansion p (pointMode H V))
    (hg : Expansion g (planeMode (-Complex.I) V))
    (hf : Expansion f (planeMode Complex.I V))
    {k C : ℝ} (hk : 0 < k) {N : ℕ} (hL : ∀ i : ℤ, i.natAbs ≤ N → k*‖H i‖^2 ≤ C) :
    k * areaEnergy (measurement B p p 1) ≤
      lowBound C * areaEnergy (measurement B g f (farPrefactor k)) +
      k * responseBound B * (2 * quadraticSum (pointMode H V) * highSum N (pointMode H V)) := by
  exact le_of_tendsto_of_tendsto
    ((parseval B hp hp 1).const_mul k)
    (((parseval B hg hf (farPrefactor k)).const_mul (lowBound C)).add tendsto_const_nhds)
    (Filter.Eventually.of_forall (comparison_block B hp hg hf hk hL))

theorem comparison_exponential (B : Response E)
    {V : ℤ → E} {H : ℤ → ℂ} {p g f : ℝ → E}
    (hp : Expansion p (pointMode H V))
    (hg : Expansion g (planeMode (-Complex.I) V))
    (hf : Expansion f (planeMode Complex.I V))
    {k C : ℝ} (hk : 0 < k) {N : ℕ} (hL : ∀ i : ℤ, i.natAbs ≤ N → k*‖H i‖^2 ≤ C)
    {D ρ : ℝ} (hd : 0 ≤ D) (hρ : 0 ≤ ρ) (hr : ρ ≤ 1)
    (ht : ∀ i : ℤ, N < i.natAbs → ‖pointMode H V i‖ ≤ D * ρ^i.natAbs) :
    k * areaEnergy (measurement B p p 1) ≤
      lowBound C * areaEnergy (measurement B g f (farPrefactor k)) +
      k * responseBound B * (2 * quadraticSum (pointMode H V) *
        (D * ρ^N * absSum (pointMode H V))) := by
  have hq : 0 ≤ quadraticSum (pointMode H V) := tsum_nonneg (fun _ => sq_nonneg _)
  refine (comparison_continuous B hp hg hf hk hL).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (high_estimate hp.2.1 hd hρ hr ht) (by positivity))
    (by unfold responseBound; positivity))

#print axioms quadratic_summable
#print axioms high_summable
#print axioms high_estimate
#print axioms tail_rectangle
#print axioms comparison_block
#print axioms comparison_continuous
#print axioms comparison_exponential
end Helmholtz.Simple.CircularData
end
