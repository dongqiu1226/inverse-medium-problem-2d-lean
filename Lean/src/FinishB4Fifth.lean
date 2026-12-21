import FinishB4Convergence

/-! For smooth elements of a simple family a fifth derivative bound
follows from the uniform Lipschitz bound for the fourth derivative.
No fifth derivative is asserted for an original C⁴,¹ element. -/
noncomputable section
namespace Helmholtz.Simple.Diff.Smoothing
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S5Prior
open Set Filter MeasureTheory
open scoped Topology ContDiff
set_option maxHeartbeats 2000000

theorem bounded_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Plane → E} {x : Plane} {M : ℝ}
    (hf : DifferentiableAt ℝ f x) (hM : 0 ≤ M)
    (h : ∀ y, ‖f y - f x‖ ≤ M * ‖y-x‖) : ‖fderiv ℝ f x‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro v
  apply le_of_tendsto ((hf.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero.norm)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  have hv := h (x + t • v)
  rw [add_sub_cancel_left,norm_smul] at hv
  change ‖t⁻¹ • (f (x+t • v)-f x)‖ ≤ M * ‖v‖
  rw [norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr ht'),mul_left_comm]
  exact hv

theorem fifth {n : Medium} {M : ℝ} (h : ContDiff ℝ ∞ n.n)
    (hM : 0 ≤ M) (hl : LipFour n M) (x : Plane) :
    ‖iteratedFDeriv ℝ 5 n.n x‖ ≤ M := by
  have hf : Differentiable ℝ (iteratedFDeriv ℝ 4 n.n) :=
    (contDiff_infty.mp h 5).differentiable_iteratedFDeriv (by norm_num)
  change ‖iteratedFDeriv ℝ (4+1) n.n x‖ ≤ M
  rw [← norm_fderiv_iteratedFDeriv]
  exact bounded_derivative (hf x) hM (fun y => hl 4 le_rfl y x)

theorem smooth_bound {S : Set Medium} (hs : SimpleFamily S)
    (hd : ∀ n ∈ S, ContDiff ℝ ∞ n.n) :
    ∃ M : ℝ, 1 ≤ M ∧ SmoothBound S M := by
  obtain ⟨M,hM,hu⟩ := uniform_fourth hs
  refine ⟨M,hM,fun n hn => ⟨hd n hn,?_⟩⟩
  obtain ⟨_,hb,hl⟩ := hu n hn
  intro j hj x
  rcases hj.eq_or_lt with rfl|hj
  · exact fifth (hd n hn) (zero_le_one.trans hM) hl x
  exact hb _ (by omega) x

theorem SmoothBound.mono {S : Set Medium} {M B : ℝ} (h : SmoothBound S M)
    (hb : M ≤ B) : SmoothBound S B :=
  fun n hn => ⟨(h n hn).1,fun i hi x => ((h n hn).2 i hi x).trans hb⟩

#print axioms fifth
end Helmholtz.Simple.Diff.Smoothing
end
