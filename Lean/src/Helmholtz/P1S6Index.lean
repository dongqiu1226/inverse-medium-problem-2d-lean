import Helmholtz.P1S6SymbolOps
import Helmholtz.P1S6Model

/-! Lemma 6.3, lines 2513–2555. Class C. Polynomial bounds on the actual contrast and refractive coefficient throughout the parameter slab. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

omit [FiniteDimensional ℝ E] in
theorem moderate_q : Moderate (fun N x => M.Q N (pos x)) := by
  refine ⟨fun N _ => (M.sq N).comp (pos (E:=E)).contDiff,fun n => ?_⟩
  obtain ⟨C,hC,h⟩ := ripple_bound M.norm M.sc M.cc n
  exact ⟨C,n,hC,fun N hn x _ => (contract (M.sq N) pos pos_le n x).trans
    (h N hn n le_rfl _)⟩

omit [FiniteDimensional ℝ E] in
theorem moderate_r : Moderate (fun _ x => M.r (pos x)) := by
  refine ⟨fun _ _ => M.sr.comp (pos (E:=E)).contDiff,fun n => ?_⟩
  obtain ⟨C,hC,h⟩ := compact_diff M.sr M.cr n
  refine ⟨C,0,hC,fun N _ x _ => ?_⟩
  rw [pow_zero,mul_one]
  exact (contract M.sr pos pos_le n x).trans (h n le_rfl _)

omit [FiniteDimensional ℝ E] in
theorem moderate_par : Moderate (E:=E) (fun _ x => par x) := by
  refine ⟨fun _ _ => (par (E:=E)).contDiff,fun n => ⟨1,0,le_rfl,fun N hn x hx => ?_⟩⟩
  rw [pow_zero,mul_one]
  cases n with
  | zero =>
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs]
    exact hx.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hn))
  | succ i => exact (linear_diff (par (E:=E)) i x).trans par_le

def index (N : ℝ) (x : Phase E) := medium M.r (M.Q N) (par x) (pos x)

omit [FiniteDimensional ℝ E] in
theorem moderate_index : Moderate M.index :=
  ((Moderate.constant 1).add M.moderate_r).add (moderate_par.product M.moderate_q)

#print axioms moderate_q
#print axioms moderate_r
#print axioms moderate_par
#print axioms index
#print axioms moderate_index
end Model
end Helmholtz.Instability.P1Flow

