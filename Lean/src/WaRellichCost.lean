import Mathlib

/-! Lemma 2.2, lines 446–480. An alternative direct multiplier proof.
All constants precede the forcing, wavenumber and solution. No approximation
of the physical coefficient by a smooth coefficient is used. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate RealInnerProductSpace
namespace Helmholtz.WaveWindow.Control

def threshold (d M : ℝ) := max 1 (8*M/d)
def resolventFactor (d M : ℝ) := 10*M/d

variable {d M k : ℝ}

theorem threshold_pos (d M : ℝ) : 0 < threshold d M :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

theorem rellich_young (hd : 0 < d) (M x y : ℝ) :
    2*M*x*y ≤ d/4*y^2 + 4*M^2/d*x^2 := by
  field_simp
  nlinarith [sq_nonneg (d*y-4*M*x)]

theorem absorb_gradient (hd : 0 < d) (hM : 0 ≤ M)
    (hk : threshold d M ≤ k) (r : ℝ) :
    8*M^2/d*r^2 ≤ d/4*(k*r)^2 := by
  have h := (div_le_iff₀ hd).mp ((le_max_right _ _).trans hk)
  have h' := pow_le_pow_left₀ (by positivity : 0 ≤ 8*M) h 2
  have h'' := mul_le_mul_of_nonneg_right h' (sq_nonneg r)
  field_simp
  nlinarith [sq_nonneg (M*r)]

theorem rellich_budget (hd : 0 < d) (hM : 0 ≤ M)
    (hk : threshold d M ≤ k) (r s v w : ℝ) :
    d/2*((k*r)^2-(resolventFactor d M*s)^2) ≤
      d*(v^2+w^2+(k*r)^2)-2*M*r*(v+w)-2*M*s*(v+w+3*k*r) := by
  have h₁ := rellich_young hd M r v
  have h₂ := rellich_young hd M r w
  have h₃ := rellich_young hd M s v
  have h₄ := rellich_young hd M s w
  have h₅ := rellich_young hd M (3*s) (k*r)
  have h₆ := absorb_gradient hd hM hk r
  have h₇ : d/2*(resolventFactor d M*s)^2 = 50*M^2/d*s^2 := by
    unfold resolventFactor
    field_simp
    ring
  rw [mul_sub,h₇]
  have h₈ : 0 ≤ M^2/d*s^2 := by positivity
  have h₉ : 0 ≤ d*(v^2+w^2) := by positivity
  ring_nf at *
  linarith

#print axioms threshold_pos
#print axioms rellich_young
#print axioms absorb_gradient
#print axioms rellich_budget
end Helmholtz.WaveWindow.Control
end
