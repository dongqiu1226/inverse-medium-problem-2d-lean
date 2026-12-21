import Helmholtz.P1S6Stencil

/-! Lemma 6.3, lines 2513–2555. Class C. Exact h and N powers for the inward step. The differentiated physical field needs only its crude order k^(m+5). -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Difference

def loss (m : ℕ) := m*(m+4)
def cost (m : ℕ) := (2*((m:ℝ)+1))^m

theorem step_loss (m : ℕ) (x : Regime) (hh : x.h ≤ 1) :
    (2*|increment m x|⁻¹)^m * x.h^(loss m) = cost m * x.N^(3*m) := by
  rw [magnitude,mesh,min_eq_left hh,loss,Nat.mul_comm m (m+4),pow_mul,
    cost,pow_mul,← mul_pow,← mul_pow]
  have hp := x.hp
  have hn := zero_lt_one.trans_le x.hn
  congr 1
  field_simp

theorem coarse_loss (m : ℕ) (x : Regime) (hh : x.h ≤ 1) :
    x.h⁻¹^(m+5) * m * |increment m x| ≤ x.h⁻¹ := by
  rw [magnitude,mesh,min_eq_left hh]
  have hp := x.hp
  have hn := zero_lt_one.trans_le x.hn
  have hg : 1 ≤ x.N^3 := one_le_pow₀ x.hn
  rw [show m+5 = m+4+1 by omega,pow_succ,inv_pow]
  calc
    _ = x.h⁻¹ * ((m:ℝ)/((m:ℝ)+1) * (x.N^3)⁻¹) := by field_simp
    _ ≤ x.h⁻¹ := by
      have hu : (m:ℝ)/((m:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      have hv : (x.N^3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hg
      exact mul_le_of_le_one_right (by positivity)
        ((mul_le_of_le_one_right (by positivity) hv).trans hu)

theorem noisy_cost (m L : ℕ) (x : Regime) (hh : x.h ≤ 1) (C : ℝ) :
    (2*|increment m x|⁻¹)^m * (C*x.h^(loss m)*x.N^L) =
      C*cost m*x.N^(3*m+L) := by
  rw [pow_add]
  calc
    _ = C*((2*|increment m x|⁻¹)^m*x.h^(loss m))*x.N^L := by ring
    _ = _ := by rw [step_loss m x hh];ring


#print axioms loss
#print axioms cost
#print axioms step_loss
#print axioms coarse_loss
#print axioms noisy_cost
end Difference
end Helmholtz.Instability.P1Flow

