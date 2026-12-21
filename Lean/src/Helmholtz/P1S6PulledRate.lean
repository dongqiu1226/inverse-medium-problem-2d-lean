import Helmholtz.P1S6Stencil
import Helmholtz.P1S6SequenceTransfer
import Helmholtz.P1S6MixedDifference

/-! Lemma 6.3, lines 2513–2555. Class C. The ordinary bounded-sequence estimate also controls one-sided differences. No continuity claim for the operator map in a symbol topology is needed. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Difference

open P1Uniform Filter

def pulled (a : ℝ → Phase E → ℝ) (m : ℕ) (x : Regime) :=
  swept a m x.N (increment m x) x.b

variable {a : ℝ → Phase E → ℝ}

theorem normalize_pulled (ha : Moderate a) (m : ℕ) (x : ℕ → Regime) :
    SymbolSequence (fun _ => 1) (fun i => ((x i).N^i)⁻¹ • pulled a m (x i)) := by
  have hs (i : ℕ) : ContDiff ℝ ∞ (pulled a m (x i)) := swept_smooth (ha.smooth _ (x i).hn) m
  refine ⟨fun i => (hs i).const_smul ((x i).N^i)⁻¹,fun n => ?_⟩
  obtain ⟨C,L,hC,h⟩ := swept_bound ha m n
  have hp : PowerBound Regime.N (fun y => C*y.N^L) :=
    ⟨C,zero_lt_one.trans_le hC,L,fun _ => le_rfl⟩
  obtain ⟨A,hA⟩ := hp.normalize Regime.hn x
  refine ⟨A,fun i y => ?_⟩
  have hk := inv_pos.mpr (pow_pos (zero_lt_one.trans_le (x i).hn) i)
  have he := h _ _ _ (x i).hn (increment_ne m _) (contained m (x i)) y
  rw [iteratedFDeriv_const_smul_apply (contDiff_infty.mp (hs i) n).contDiffAt,
    norm_smul,Real.norm_of_nonneg hk.le,mul_one]
  exact (mul_le_mul_of_nonneg_left he hk.le).trans (hA i)

theorem pulled_rate (ha : Moderate a) (m : ℕ) (L : ℝ → Slice E →ₗ[ℝ] F)
    (h : LinearSequence (fun _ => 1) (fun v d => L v d)) :
    Rate 0 (fun x => L x.h (pulled a m x)) := by
  apply Rate.iff_semi.mpr
  apply uniform_threshold Regime.hn Regime.hp 1
  intro x hx
  obtain ⟨C,hC⟩ := h _ (fun k => (x k).hp) hx _ (normalize_pulled ha m x)
  refine ⟨C,hC.mono fun k hk => ?_⟩
  have hc := inv_pos.mpr (pow_pos (zero_lt_one.trans_le (x k).hn) k)
  dsimp only at hk
  rw [map_smul,norm_smul,Real.norm_of_nonneg hc.le] at hk
  simpa only [pow_one,pow_zero,div_one] using hk

theorem difference_rate (ha : Moderate a) (m : ℕ) (L : ℝ → Slice E →ₗ[ℝ] F)
    (h : LinearSequence (fun _ => 1) (fun v d => L v d)) :
    Rate 0 (fun x => step (increment m x) m (fun u => L x.h (a x.N ∘ pin u)) x.b) := by
  simp only [points_linear]
  exact pulled_rate ha m L h


#print axioms pulled
#print axioms normalize_pulled
#print axioms pulled_rate
#print axioms difference_rate
end Difference
end Helmholtz.Instability.P1Flow

