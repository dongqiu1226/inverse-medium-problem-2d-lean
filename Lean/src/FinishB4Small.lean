import FinishB4Family
import FinishB4Open
import HourPriorEntry

/-! §5, main.tex 242–249. One positive contrast threshold suffices for
all admissible orders. The proof controls C² limits of the class,
including positivity, before restricting to the half-radius support. -/
noncomputable section
namespace Helmholtz.Simple.Diff.Smoothing
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayForms Helmholtz.Convexity
open Helmholtz.Nontrapping.PhysicalPrior (vacuum)
open Helmholtz.P1S5Flow (smallClass)
open Helmholtz.Concentration.Shortening.Rounding.Coarse (LinearPeano)
open Set Filter Metric
open scoped Topology ContDiff
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 512

def straight (x v : Plane) (t : ℝ) := (x+t • v,v)

theorem straight_solution (x v : Plane) : solution vacuum x v (straight x v) := by
  refine ⟨by simp [straight],?_⟩
  intro t
  have ha (y u : Plane) : accelerationTerm vacuum y u = 0 := by
    simp [accelerationTerm,gradient,vacuum]
  rw [ha,neg_zero]
  simpa only [straight,one_smul] using!
    (((hasDerivAt_id' t).smul_const v).const_add x).prodMk (hasDerivAt_const t v)

theorem vacuum_simple {R : ℝ} (hR : 1 ≤ R) : SimpleDisc vacuum R := by
  have hc : ContDiff ℝ 2 vacuum.n := contDiff_const
  refine ⟨hR,hc,?_⟩
  intro x hx
  refine ⟨straight x,fun v => x+v,?_,?_,?_,?_⟩
  · intro v
    have h := straight_solution x v
    exact ⟨h,fun _ hz => phase_uniqueness hc hz.2 h.2 (hz.1.trans h.1.symm),
      by simp [straight]⟩
  · intro v hv
    have hpos := norm_pos_iff.mpr hv
    let t := (R+1+‖x‖)/‖v‖
    have ht : 0 < t := div_pos (by linarith [norm_nonneg x]) hpos
    refine ⟨t,ht,?_⟩
    have hh := norm_sub_le (x+t • v) x
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.le,
      show t*‖v‖ = R+1+‖x‖ from div_mul_cancel₀ _ hpos.ne'] at hh
    change R < ‖x+t • v‖
    linarith
  · intro y hy
    have he : x+(y-x) = y := by abel
    refine ⟨y-x,⟨he,geodesic_chord_inside hc hR (straight_solution x (y-x))
      (mem_closedBall_zero_iff.mp hx) ?_⟩,?_⟩
    · simpa only [straight,one_smul,he] using (mem_closedBall_zero_iff.mp hy)
    intro w hw
    exact add_left_cancel (hw.1.trans he.symm)
  intro v _
  have hd : HasFDerivAt (fun w : Plane => x+w) (ContinuousLinearMap.id ℝ Plane) v :=
    (hasFDerivAt_id (𝕜:=ℝ) v).const_add x
  exact ⟨hd.differentiableAt,by rw [hd.fderiv]; exact Function.bijective_id⟩

theorem close_vacuum {l : ℕ} {β ε d : ℝ} {n : Medium} (hl : 2 ≤ l)
    (hn : n ∈ regular l β ε) (he : ε < d) : Close 2 d n.n vacuum.n := by
  intro j hj x
  have hd : ContDiff ℝ j n.n := (native hn).of_le (by exact_mod_cast hj.trans hl)
  have hb := HourD.regular_jets hn j (hj.trans hl) x
  change ‖iteratedFDeriv ℝ j (n.n - fun _ => 1) x‖ ≤ ε at hb
  rw [iteratedFDeriv_sub hd contDiff_const,Pi.sub_apply] at hb
  exact hb.trans_lt he

theorem regular_simple (hp : LinearPeano) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/3 ∧ ∀ (l : ℕ) (β ε : ℝ), 0 < β → β ≤ 1 →
      5 ≤ (l:ℝ)+β → 0 ≤ ε → ε ≤ η → SimpleFamily (regular l β ε) := by
  obtain ⟨d,hd,hop⟩ := simple_open hp vacuum 1 (vacuum_simple le_rfl)
  let η := min (d/3) (1/3)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have h₁ : η ≤ 1/3 := min_le_right _ _
  have h₂ : η ≤ d/3 := min_le_left _ _
  refine ⟨η,hη,h₁,?_⟩
  intro l β ε hb hv hm he hu
  have hl : 2 ≤ l := by exact_mod_cast (by linarith : (2:ℝ) ≤ (l:ℝ))
  refine ⟨regular_class hb hv hm (by linarith : 0 < ε+1) (increase (by linarith)),?_⟩
  intro u g hU hg ht
  obtain ⟨i,hi⟩ := (ht η hη).exists
  have hi' : Close 2 η (u i).n g := hi
  have hclose := hi'.symm.trans (close_vacuum hl (hU i) (by linarith : ε < 2*η))
  have hpos (x : Plane) : 0 < g x := by
    have hx : ‖g x-1‖ < η+2*η := hclose.point x
    rw [Real.norm_eq_abs] at hx
    linarith [(abs_lt.mp hx).1]
  obtain ⟨m,hm'⟩ := realize_medium hg.continuous hpos
    (fun x hx => exterior_limit (u:=u) ht hx)
  refine ⟨m,hm',hop m ?_ ?_⟩
  · rw [hm']; exact hg
  rw [hm']
  exact hclose.mono le_rfl (by linarith)

theorem small_simple (hp : LinearPeano) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/3 ∧ ∀ (l : ℕ) (β ε : ℝ), 0 < β → β ≤ 1 →
      5 ≤ (l:ℝ)+β → 0 ≤ ε → ε ≤ η → SimpleFamily (smallClass l β ε) := by
  obtain ⟨η,hη,h₁,h⟩ := regular_simple hp
  exact ⟨η,hη,h₁,fun l β ε hb hv hm he hε =>
    simple_subset (h l β ε hb hv hm he hε) small_regular⟩

#print axioms regular_simple
#print axioms small_simple
end Helmholtz.Simple.Diff.Smoothing
end
