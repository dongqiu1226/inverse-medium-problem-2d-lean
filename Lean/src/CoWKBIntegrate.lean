import CoWKBTrace

/-! Paper 1538–1540. A uniform error per source suffices, including a
pointwise restoration of the original secondary term. Outside the
observation set we use the zero extension of the error. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff ENNReal ComplexConjugate
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration Helmholtz.Concentration.Virial

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {E : Set (X × Z)} {f v : X × Z → ℂ} {A B D : ℝ}

theorem squareBound.cut (he : MeasurableSet E)
    (hf : AEStronglyMeasurable f (μ.prod ν))
    (hv : ∀ᵐ z ∂ν, squareBound μ (fun x ↦ v (x,z)) A)
    (hb : 0 ≤ B) (he' : ∀ p ∈ E, ‖f p‖ ≤ ‖v p‖ + B) :
    squareBound ((μ.prod ν).restrict E) f
      (Real.sqrt (ν Set.univ).toReal*Real.sqrt (2*A^2+2*B^2*(μ Set.univ).toReal)) := by
  have hm := hf.indicator he
  have hh : ∀ᵐ z ∂ν, squareBound μ (fun x ↦ E.indicator f (x,z))
      (Real.sqrt (2*A^2+2*B^2*(μ Set.univ).toReal)) := by
    filter_upwards [hv,hm.prod_swap.prodMk_left] with z hz hme
    apply hz.max hme hb
    apply Filter.Eventually.of_forall
    intro x
    by_cases hx : (x,z) ∈ E
    · rw [Prod.swap_prod_mk,Set.indicator_of_mem hx]
      exact he' _ hx
    · rw [Prod.swap_prod_mk,Set.indicator_of_notMem hx,norm_zero]
      exact add_nonneg (norm_nonneg _) hb
  obtain ⟨hi,hb'⟩ := squareBound.sections hm hh
  have heq : (fun x ↦ ‖E.indicator f x‖^2) = E.indicator (fun x ↦ ‖f x‖^2) := by
    funext x
    by_cases hx : x ∈ E <;> simp [hx]
  rw [heq,integrable_indicator_iff he] at hi
  rw [heq,integral_indicator he] at hb'
  exact ⟨hi,hb'⟩

def uniformCost (μ : Measure X) (ν : Measure Z) (A B : ℝ) :=
  Real.sqrt (ν Set.univ).toReal*Real.sqrt (2*A^2+2*B^2*(μ Set.univ).toReal)

theorem integrated_rate (hd : 0 < D) (he : MeasurableSet E)
    (hf : AEStronglyMeasurable f (μ.prod ν))
    (hv : ∀ᵐ z ∂ν, squareBound μ (fun x ↦ v (x,z)) (A/D))
    (hb : 0 ≤ B) (he' : ∀ p ∈ E, ‖f p‖ ≤ ‖v p‖ + B/D) :
    squareBound ((μ.prod ν).restrict E) f (uniformCost μ ν A B/D) := by
  apply (squareBound.cut he hf hv (div_nonneg hb hd.le) he').scale
  unfold uniformCost
  simp only [div_pow,mul_pow,Real.sq_sqrt ENNReal.toReal_nonneg]
  rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  apply le_of_eq
  field_simp
  <;> ring

theorem sqrt_loss {k B : ℝ} (hk : 1 ≤ k) (hb : 0 ≤ B) :
    B/(k*Real.sqrt k) ≤ B/k := by
  have hp : 0 < k := by linarith
  have he : 1 ≤ Real.sqrt k := by simpa using Real.sqrt_le_sqrt hk
  exact div_le_div_of_nonneg_left hb hp (le_mul_of_one_le_right hp.le he)

#print axioms squareBound.cut
#print axioms integrated_rate
#print axioms sqrt_loss
end Helmholtz.Paper.WKB
end
