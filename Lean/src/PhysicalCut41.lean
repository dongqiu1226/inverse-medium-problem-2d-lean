import PhysicalBlock41
import HourDBand

/-! A concrete cutoff for the paper and the complete radial data
needed to sum its rescalings. The small-frequency integrals follow
separately from continuity of the physical far field. -/
noncomputable section
namespace Helmholtz.Main.Block41
open Set Filter MeasureTheory Metric Helmholtz.Acoustic
open Helmholtz.Data (Medium Forward mismatch)
open Helmholtz.Nontrapping Helmholtz.Nontrapping.LongChain
open Helmholtz.HourD (ClassicalFacts forward_continuous)
open scoped Topology ContDiff

def bump : ContDiffBump (3/2:ℝ) := ⟨1/2,3/4,by norm_num,by norm_num⟩
def core (r : ℝ) : ℂ := (bump r:ℂ)

theorem core_cut : Cut core := by
  have hz (r : ℝ) (hr : r ∉ Icc (3/4:ℝ) (9/4)) : core r = 0 := by
    have he : bump.rOut ≤ dist r (3/2:ℝ) := by
      rw [Real.dist_eq]
      change 3/4 ≤ |r-3/2|
      by_contra! hp
      obtain ⟨h₁,h₂⟩ := abs_lt.mp hp
      exact hr ⟨by linarith,by linarith⟩
    rw [core,bump.zero_of_le_dist he,Complex.ofReal_zero]
  refine ⟨?_,?_,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro ξ
    by_cases h : ξ = 0
    · subst ξ
      have he : (fun z : Plane => core ‖z‖) =ᶠ[𝓝 0] (fun _ => 0) := by
        filter_upwards [ball_mem_nhds (0:Plane) (by norm_num : (0:ℝ)<3/4)] with x hx
        exact hz _ (fun hh => (not_le.mpr (by simpa using mem_ball.mp hx : ‖x‖ < 3/4)) hh.1)
      exact contDiffAt_const.congr_of_eventuallyEq he
    exact (Complex.ofRealCLM.contDiff.comp bump.contDiff).contDiffAt.comp ξ
      (contDiffAt_norm ℝ h)
  · have sub : tsupport (fun z : Plane => core ‖z‖) ⊆
        (fun z : Plane => ‖z‖) ⁻¹' Icc (3/4:ℝ) (9/4) := by
      apply closure_minimal _ (isClosed_Icc.preimage continuous_norm)
      intro z h
      by_contra hn
      exact h (hz ‖z‖ hn)
    intro z h
    obtain ⟨hl,hu⟩ := sub h
    change 3/4 ≤ ‖z‖ at hl
    change ‖z‖ ≤ 9/4 at hu
    exact ⟨by linarith,by linarith⟩
  intro r hr
  have h : r ∈ closedBall (3/2:ℝ) bump.rIn := by
    rw [mem_closedBall,Real.dist_eq]
    change |r-3/2| ≤ 1/2
    exact abs_le.mpr ⟨by linarith [hr.1],by linarith [hr.2]⟩
  rw [core,bump.one_of_mem_closedBall h,Complex.ofReal_one]

theorem radial_data {S : Set Medium} {F : Forward} {Y : Radial.Profile}
    (facts : ClassicalFacts Y) (hf : ForwardProblem S F)
    (reg : ∀ u ∈ S, ContDiff ℝ 1 u.n)
    (est : Bound S F core) :
    ∃ b : RadialBlocks S F, b.ℓ = core := by
  obtain ⟨T,a,b,C,d,L,sym,ha,hb,hC,hd,hL,H⟩ := est
  refine ⟨⟨core,(fun u v h => T h (contrast u v)),a,b,d,C,L,ha,hb,hd,hC,hL,
    core_cut.2.2,?_,?_,?_⟩,rfl⟩
  · exact fun u _ v _ _ hh => radial_representation T core sym u v hh
  · intro u hu v hv κ K hk
    have he : ContinuousOn (mismatch F u v) (Icc κ K) :=
      ((forward_continuous facts hf hu (reg u hu)).sub
        (forward_continuous facts hf hv (reg v hv))).norm.mono (fun _ hx => hk.trans_le hx.1)
    exact (he.pow 2).integrableOn_compact isCompact_Icc
  exact fun u hu v hv h hh hs => (H u hu v hv h hh hs).2

#print axioms core_cut
#print axioms radial_data
end Helmholtz.Main.Block41
end
