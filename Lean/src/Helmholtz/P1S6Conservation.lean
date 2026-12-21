import Helmholtz.P1S6Annulus

/-! Lemma 6.3, lines 2513–2555. Class C. Every coefficient identity in the truncated Weyl expansion holds globally. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

variable (e : Fin 2 → E) {N b : ℝ}

theorem HR (hn : 1 ≤ N) (adm : M.Admissible N b) (m : ℕ) (x : E × E) :
    M.H N b (M.T lee e m N) x + M.R lee e m N (pin b x) =
      γ E x.1 * M.source lee e m N (pin b x) := by
  unfold T
  rw [M.H_localize (M.coefficient_bound lee e m) hn, M.R_exact lee e adm,
    add_assoc, add_neg_cancel,add_zero]
  rcases le_or_gt ‖x.1‖ 4 with hx|hx
  · rw [M.coefficient_transport lee e hn adm m _ hx]
  rw [γ_zero (by linarith : 3 ≤ ‖x.1‖),zero_mul,zero_mul]

theorem recover_source (hn : 1 ≤ N) (adm : M.Admissible N b) (x : E × E) :
    M.H N b (M.T lee e 0 N) x + M.R lee e 0 N (pin b x) =
      M.initialSource N (pin b x) := by
  rw [M.HR lee e hn adm, source]
  rcases le_or_gt ‖x.1‖ 2 with hx|hx
  · rw [γ_one hx,one_mul]
  have hq : M.Q N (pos (pin b x)) = 0 := adm.support _ (by change 1/2 < ‖x.1‖;linarith)
  unfold initialSource
  rw [hq,zero_mul,mul_zero]

theorem recover_higher (hn : 1 ≤ N) (adm : M.Admissible N b) (n : ℕ) (x : E × E) :
    M.H N b (M.T lee e (n+1) N) x + M.R lee e (n+1) N (pin b x) +
      ∑ j : Fin (n+1), M.D e (n+1-j.val) N (M.T lee e j.val N) (pin b x) = 0 := by
  rw [M.HR lee e hn adm, source, mul_neg, Finset.mul_sum]
  exact neg_add_eq_zero.mpr (Finset.sum_congr rfl fun j _ =>
    (M.D_localize (M.coefficient_bound lee e j.val) hn e (n+1-j.val) (pin b x)).symm)

#print axioms HR
#print axioms recover_source
#print axioms recover_higher
end Model
end Helmholtz.Instability.P1Flow

