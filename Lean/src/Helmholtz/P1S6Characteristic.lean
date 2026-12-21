import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Helmholtz.P1S6EnergyJet

/-! Lemma 6.3, lines 2513–2555. Class C. A concrete characteristic cutoff and the initial source. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

open Filter
open scoped Topology

def cutoff : ContDiffBump (0:ℝ) := ⟨1/16,1/8,by norm_num,by norm_num⟩

theorem cutoff_one {s : ℝ} (h : |s| ≤ 1/16) : cutoff s = 1 :=
  cutoff.one_of_mem_closedBall (by simpa [Metric.mem_closedBall,cutoff] using h)

theorem cutoff_zero {s : ℝ} (h : 1/8 ≤ |s|) : cutoff s = 0 :=
  cutoff.zero_of_le_dist (by simpa [cutoff] using h)

def shell (N : ℝ) := cutoff ∘ M.p N

omit [FiniteDimensional ℝ E] in
theorem shell_zero {N : ℝ} (hn : 1 ≤ N) {x : Phase E} (hx : 1/8 < |M.p N x|) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (M.shell N) x‖ = 0 := by
  have he : M.shell N =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [((M.p_smooth hn).continuous.abs.continuousAt.eventually (lt_mem_nhds hx))]
      with y hy using cutoff_zero (le_of_lt hy)
  rw [(he.iteratedFDeriv (𝕜:=ℝ) n).eq_of_nhds]
  cases n with
  | zero => rw [norm_iteratedFDeriv_zero,norm_zero]
  | succ n => rw [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]

theorem moderate_shell : Moderate M.shell := by
  refine ⟨fun N hn => cutoff.contDiff.comp (M.p_smooth hn),fun n => ?_⟩
  obtain ⟨C,L,hC,h⟩ := M.p_upto n
  obtain ⟨D,hD,j⟩ := compact_diff cutoff.contDiff cutoff.hasCompactSupport n
  let A := (n.factorial:ℝ)*D*C^n
  refine ⟨max 1 A,L*n,le_max_left _ _,fun N hn x hx => ?_⟩
  have hp := zero_le_one.trans hn
  rcases le_or_gt |M.p N x| (1/8) with hs|hs
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right 1 A) (pow_nonneg hp _))
    have hv := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (n:=L) hn)
    have hh (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ n) :
        ‖iteratedFDeriv ℝ i (M.p N) x‖ ≤ (C*N^L)^i :=
      (h N hn x hx (by linarith) i hi').trans (le_self_pow₀ hv (by omega))
    unfold A
    refine (norm_iteratedFDeriv_comp_le (contDiff_infty.mp cutoff.contDiff n)
      (contDiff_infty.mp (M.p_smooth hn) n) le_rfl x (fun i hi => j i hi _) hh).trans_eq ?_
    rw [pow_mul,mul_pow]
    ring
  · rw [M.shell_zero hn hs n]
    exact mul_nonneg (zero_le_one.trans (le_max_left _ _)) (pow_nonneg hp _)

def initialSource (N : ℝ) (x : Phase E) := M.Q N (pos x) * M.shell N x

theorem moderate_initial : Moderate M.initialSource :=
  M.moderate_q.product M.moderate_shell

#print axioms cutoff
#print axioms cutoff_one
#print axioms cutoff_zero
#print axioms shell
#print axioms shell_zero
#print axioms moderate_shell
#print axioms initialSource
#print axioms moderate_initial
end Model
end Helmholtz.Instability.P1Flow

