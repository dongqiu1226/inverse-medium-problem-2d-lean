import Helmholtz.P1S6CommutatorTerms

/-! Lemma 6.3, lines 2513–2555. Class C. Explicit symbols for the truncated primitive and the incoming remainder. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

variable (e : Fin 2 → E) {N b : ℝ}

def T (m : ℕ) (N : ℝ) := localize (M.coefficient lee e m N)
def R (m : ℕ) (N : ℝ) (x : Phase E) := edge (project x) * M.coefficient lee e m N x

theorem T_bound (m : ℕ) : Moderate (M.T lee e m) :=
  moderate_γ.product (M.coefficient_bound lee e m)

theorem R_bound (m : ℕ) : Moderate (M.R lee e m) :=
  moderate_edge.product (M.coefficient_bound lee e m)

theorem T_support (adm : M.Admissible N b) {x : E × E} (m : ℕ)
    (h : M.T lee e m N (pin b x) ≠ 0) : ‖x.1‖ ≤ 3 ∧ ‖x.2‖ ≤ 2 := by
  have hz : γ E x.1 ≠ 0 := fun hh => h (mul_eq_zero_of_left hh _)
  have hc : M.coefficient lee e m N (pin b x) ≠ 0 := fun hh => h (mul_eq_zero_of_right _ hh)
  have ht : x ∈ M.traced lee N b := by
    by_contra h'
    exact hc (M.coefficient_zero lee e adm m h')
  exact ⟨le_of_not_ge (fun he => hz (γ_zero he)),(M.rays lee adm).speed ⟨x,ht.1⟩⟩

theorem R_support (adm : M.Admissible N b) {x : E × E} (m : ℕ)
    (h : M.R lee e m N (pin b x) ≠ 0) :
    2 ≤ ‖x.1‖ ∧ ‖x.1‖ ≤ 3 ∧ inner ℝ x.1 x.2 < -(1/20) ∧
    1/2 ≤ ‖x.2‖ ∧ ‖x.2‖ ≤ 2 := by
  have hz : edge x ≠ 0 := fun hh => h (mul_eq_zero_of_left hh _)
  have hc : M.coefficient lee e m N (pin b x) ≠ 0 := fun hh => h (mul_eq_zero_of_right _ hh)
  have lo : 2 ≤ ‖x.1‖ := by
    by_contra! he
    exact hz (by simp [edge,γ_flat (Or.inl he)])
  have hi : ‖x.1‖ ≤ 3 := by
    by_contra! he
    exact hz (by simp [edge,γ_flat (Or.inr he)])
  exact ⟨lo,hi,M.coefficient_incoming lee e adm m lo hi hc⟩

theorem R_exact (adm : M.Admissible N b) (m : ℕ) (x : E × E) :
    M.R lee e m N (pin b x) =
      -(M.coefficient lee e m N (pin b x) * fderiv ℝ (γ E) x.1 ((2:ℝ) • x.2)) := by
  change edge x * _ = _
  by_cases h : x ∈ M.traced lee N b
  · unfold edge
    have hp : ‖x.2‖ ≤ 2 := (M.rays lee adm).speed ⟨x,h.1⟩
    rw [γ_one hp]
    ring
  rw [M.coefficient_zero lee e adm m h]
  ring

#print axioms T
#print axioms R
#print axioms T_bound
#print axioms R_bound
#print axioms T_support
#print axioms R_support
#print axioms R_exact
end Model
end Helmholtz.Instability.P1Flow

