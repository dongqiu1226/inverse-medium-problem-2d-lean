import Helmholtz.P1S6SymbolOps
import Helmholtz.P1S6TimeJet
import Helmholtz.P1S6PhaseFlow

/-! Lemma 6.3, lines 2513–2555. Class C. The finite-time transport integral preserves polynomial seminorms, including mixed b derivatives. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def carry (a : ℝ → Phase E → F) (N : ℝ) :=
  timeIntegral 19 (fun t => a N ∘ M.Φ lee N t)

theorem moderate_carry {a : ℝ → Phase E → F} (ha : Moderate a) :
    Moderate (M.carry lee a) := by
  have hs (N : ℝ) (hn : 1 ≤ N) : ContDiff ℝ ∞
      (Function.uncurry fun t => a N ∘ M.Φ lee N t) :=
    (ha.smooth N hn).comp (M.smooth_phase lee N)
  refine ⟨fun N hn => smooth_time (hs N hn) _,fun n => ?_⟩
  obtain ⟨C,L,hC,h⟩ := ha.upto n
  obtain ⟨D,R,hD,j⟩ := M.phase_jet n 19
  let B : ℝ := n.factorial * C * D^n * 19
  refine ⟨max 1 B, L+R*n, le_max_left _ _,fun N hn x hx => ?_⟩
  have hp := zero_le_one.trans hn
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right 1 B) (pow_nonneg hp _))
  unfold B
  rw [show (n.factorial:ℝ)*C*D^n*19*N^(L+R*n) =
    n.factorial*(C*N^L)*(D*N^R)^n * 19 by rw [pow_add,pow_mul,mul_pow];ring]
  apply bound_time (hs N hn) (by norm_num)
  intro t ht
  have ht' : ContDiff ℝ ∞ (M.Φ lee N t) :=
    (M.smooth_phase lee N).comp (contDiff_const.prodMk contDiff_id)
  exact norm_iteratedFDeriv_comp_le (contDiff_infty.mp (ha.smooth N hn) n)
    (contDiff_infty.mp ht' n) le_rfl x (h N hn _ (by rwa [M.parameter])) (j lee N hn x hx t ht)

theorem moderate_primitive {a : ℝ → Phase E → F} (ha : Moderate a) :
    Moderate (fun N x => -M.carry lee a N x) :=
  (M.moderate_carry lee ha).neg

#print axioms carry
#print axioms moderate_carry
#print axioms moderate_primitive
end Model
end Helmholtz.Instability.P1Flow

