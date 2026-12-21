import CoChoice

/- Paper 3087–3100, 3120–3127, 3160–3166.
The leading coefficient uses its exact formula at j = 1. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ComplexConjugate ContDiff Polynomial
namespace Helmholtz.Concentration.MetricPair

def aStar (m : ℝ) := m - 5/2
def phaseExponent (m : ℝ) (j : ℕ) := (j:ℝ)*aStar m+2
def metricExponent (m : ℝ) (j : ℕ) := (j:ℝ)*aStar m+1

theorem exponent_balance {j k : ℕ} {l : Fin k → ℕ}
    (hl : (∑ i, l i)+1 = j) (m : ℝ) :
    m-(k:ℝ)+(∑ i, (phaseExponent m (l i)-1)) = phaseExponent m j + 1/2 := by
  have he : (∑ i, (l i : ℝ)) + 1 = (j:ℝ) := by exact_mod_cast hl
  simp only [phaseExponent,add_sub_assoc,Finset.sum_add_distrib,
    ← Finset.sum_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← he]
  unfold aStar
  ring

theorem gradient_order (m : ℝ) (j : ℕ) :
    phaseExponent m j - 1 = metricExponent m j := by
  unfold phaseExponent metricExponent
  ring

theorem energy_pair (m : ℝ) {j i : ℕ} (hi : i ≤ j) :
    phaseExponent m i - 1 + (phaseExponent m (j-i) - 1) = metricExponent m j + 1 := by
  unfold phaseExponent metricExponent
  rw [Nat.cast_sub hi]
  ring

theorem higher_order {m : ℝ} {j : ℕ} (hm : 5 ≤ m) (hj : 2 ≤ j) :
    2*m-4 ≤ metricExponent m j ∧
    m-1 ≤ 2*m-6 ∧ 2*m-6 ≤ metricExponent m j - (j:ℝ) := by
  have hj' : (2:ℝ) ≤ j := by exact_mod_cast hj
  unfold metricExponent aStar
  constructor
  · nlinarith
  constructor
  · linarith
  nlinarith

theorem leading_wins {m : ℝ} (hm : 5 ≤ m) :
    m + 1/2 + 1/2 ≤ 2*m-4 ∧ 1 ≤ 2*m-4-m := by constructor <;> linarith

theorem tail_over_rescaled {m h : ℝ} {j : ℕ}
    (hm : 5 ≤ m) (hj : 2 ≤ j) (hh : 0 < h) (hs : h ≤ 1) (s : ℕ) :
    h^(metricExponent m j - (s:ℝ)) / h^j ≤ h^(m-1-(s:ℝ)) := by
  have he := (higher_order hm hj).2
  rw [← Real.rpow_natCast h j,← Real.rpow_sub hh]
  exact Real.rpow_le_rpow_of_exponent_ge hh hs (by linarith [he.1,he.2])

#print axioms exponent_balance
#print axioms gradient_order
#print axioms energy_pair
#print axioms higher_order
#print axioms leading_wins
#print axioms tail_over_rescaled
end Helmholtz.Concentration.MetricPair
end
