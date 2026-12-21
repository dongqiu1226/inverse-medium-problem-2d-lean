import Helmholtz.P1S6Differential
import Helmholtz.P1S6EllipticInverse

/-! Lemma 6.3, lines 2513–2555. Class C. Real coefficients for c # p with the powers (h/(2i))^j factored out. All mixed position-momentum derivatives of p vanish. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

variable (e : Fin 2 → E)

def contraction (l r : List (Phase E)) (N : ℝ) (a : Phase E → ℝ) (x : Phase E) :=
  word l a x * word r (M.p N) x

def cpTerm (j : ℕ) (v : Fin j → Fin 2) (N : ℝ) (a : Phase E → ℝ) (x : Phase E) :=
  M.contraction (frequencyWord e v) (coordinateWord e v) N a x +
    (-1:ℝ)^j * M.contraction (coordinateWord e v) (frequencyWord e v) N a x

def cp (j : ℕ) (N : ℝ) (a : Phase E → ℝ) (x : Phase E) :=
  (j.factorial:ℝ)⁻¹ * ∑ v : Fin j → Fin 2, M.cpTerm e j v N a x

omit [FiniteDimensional ℝ E] in
theorem contraction_bound {a : ℝ → Phase E → ℝ}
    (ha : Weighted (fun x => (W x)⁻¹) a) (l r : List (Phase E)) :
    Moderate (fun N => M.contraction l r N (a N)) := by
  apply Weighted.trivial_iff.mp
  have h := (ha.ordered l).product (M.p_order.ordered r)
  exact h.grow (fun x => (inv_mul_cancel₀ (W_pos x).ne').le)

omit [FiniteDimensional ℝ E] in
theorem cp_bound {a : ℝ → Phase E → ℝ}
    (ha : Weighted (fun x => (W x)⁻¹) a) (j : ℕ) :
    Moderate (fun N => M.cp e j N (a N)) := by
  have hh (v : Fin j → Fin 2) : Moderate (fun N => M.cpTerm e j v N (a N)) :=
    (M.contraction_bound ha (frequencyWord e v) (coordinateWord e v)).add
      ((Moderate.constant ((-1:ℝ)^j)).product
        (M.contraction_bound ha (coordinateWord e v) (frequencyWord e v)))
  exact (Moderate.constant ((j.factorial:ℝ)⁻¹)).product
    (Moderate.sum_all (fun v N => M.cpTerm e j v N (a N)) hh)

omit [FiniteDimensional ℝ E] in
theorem divide_order {a : ℝ → Phase E → ℝ} (ha : Moderate a) :
    Weighted (fun x => (W x)⁻¹) (fun N x => M.inverseSymbol N x * a N x) := by
  have h := M.inverse_order.product (Weighted.trivial_iff.mpr ha)
  exact h.grow (fun _ => (mul_one _).le)

#print axioms contraction
#print axioms cpTerm
#print axioms cp
#print axioms contraction_bound
#print axioms cp_bound
#print axioms divide_order
end Model
end Helmholtz.Instability.P1Flow

