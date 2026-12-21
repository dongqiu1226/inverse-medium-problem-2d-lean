import Helmholtz.P1S6TransportLaw

/-! Lemma 6.3, lines 2513–2555. Class C. A spatial cutoff and a compactly supported representative of its Hamilton derivative. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

open Filter
open scoped Topology

def γ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : ContDiffBump (0:E) :=
  ⟨2,3,by norm_num,by norm_num⟩

omit [FiniteDimensional ℝ E] in
theorem γ_one {z : E} (hz : ‖z‖ ≤ 2) : γ E z = 1 :=
  (γ E).one_of_mem_closedBall (by simpa [Metric.mem_closedBall,γ] using hz)

omit [FiniteDimensional ℝ E] in
theorem γ_zero {z : E} (hz : 3 ≤ ‖z‖) : γ E z = 0 :=
  (γ E).zero_of_le_dist (by simpa [γ] using hz)

omit [FiniteDimensional ℝ E] in
theorem γ_flat {z : E} (hz : ‖z‖ < 2 ∨ 3 < ‖z‖) : fderiv ℝ (γ E) z = 0 := by
  rcases hz with h|h
  · have he : γ E =ᶠ[𝓝 z] (fun _ => (1:ℝ)) := by
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds h)]
        with y hy using γ_one (le_of_lt hy)
    exact ((hasFDerivAt_const 1 z).congr_of_eventuallyEq he).fderiv
  · have he : γ E =ᶠ[𝓝 z] (fun _ => (0:ℝ)) := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h)]
        with y hy using γ_zero (le_of_lt hy)
    exact ((hasFDerivAt_const 0 z).congr_of_eventuallyEq he).fderiv

def edge (x : E × E) := -(γ E x.2 * fderiv ℝ (γ E) x.1 ((2:ℝ) • x.2))

omit [FiniteDimensional ℝ E] in
theorem edge_smooth : ContDiff ℝ ∞ (edge (E:=E)) := by
  have hg : ContDiff ℝ ∞ (γ E) := (γ E).contDiff
  have hd := (contDiff_infty_iff_fderiv.mp hg).2
  exact ((hg.comp contDiff_snd).mul ((hd.comp contDiff_fst).clm_apply
    ((contDiff_const (c:=(2:ℝ))).smul contDiff_snd))).neg

theorem edge_compact : HasCompactSupport (edge (E:=E)) := by
  let := FiniteDimensional.proper ℝ E
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0:E) 3).prod (isCompact_closedBall (0:E) 3))
  intro x hx
  change edge x ≠ 0 at hx
  constructor
  · rw [Metric.mem_closedBall,dist_zero_right]
    by_contra! h
    exact hx (by simp [edge,γ_flat (Or.inr h)])
  · rw [Metric.mem_closedBall,dist_zero_right]
    by_contra! h
    exact hx (by simp [edge,γ_zero h.le])

theorem moderate_γ : Moderate (E:=E) (fun _ x => γ E (pos x)) := by
  refine ⟨fun _ _ => (γ E).contDiff.comp (pos (E:=E)).contDiff,fun n => ?_⟩
  obtain ⟨C,hC,h⟩ := compact_diff (γ E).contDiff (γ E).hasCompactSupport n
  refine ⟨C,0,hC,fun N _ x _ => ?_⟩
  rw [pow_zero,mul_one]
  exact (contract (γ E).contDiff pos pos_le n x).trans (h n le_rfl _)

set_option maxHeartbeats 600000 in
theorem moderate_edge : Moderate (E:=E) (fun _ x => edge (project x)) := by
  refine ⟨fun _ _ => (edge_smooth (E:=E)).comp (project (E:=E)).contDiff,fun n => ?_⟩
  obtain ⟨C,hC,h⟩ := compact_diff (edge_smooth (E:=E)) edge_compact n
  refine ⟨C,0,hC,fun N _ x _ => ?_⟩
  rw [pow_zero,mul_one]
  exact (contract (edge_smooth (E:=E)) (project (E:=E)) (project_le (E:=E)) n x).trans (h n le_rfl _)

#print axioms γ
#print axioms γ_one
#print axioms γ_zero
#print axioms γ_flat
#print axioms edge
#print axioms edge_smooth
#print axioms edge_compact
#print axioms moderate_γ
#print axioms moderate_edge
end Model
end Helmholtz.Instability.P1Flow

