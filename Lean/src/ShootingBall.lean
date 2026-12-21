import SmallGeometry

/- Build actual connecting trajectories for small C¹,¹ coefficients.
Take the product of the initial momentum and the flight time as the
unknown. This avoids differentiating polar coordinates at the origin. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Virial

abbrev LaunchBall := ↥(closedBall (0:Plane) 1)
def origin : LaunchBall := ⟨0,by simp⟩

theorem launch_norm (v : LaunchBall) : ‖(v:Plane)‖ ≤ 1 := by
  simpa only [mem_closedBall,dist_zero_right] using v.property

theorem solve_displacement {G : LaunchBall → Plane} {x y : Plane}
    (hz : G origin = x) (h : ‖y-x‖ ≤ 1)
    (hg : ∀ v w : LaunchBall,
      ‖G v - G w - (2:ℝ) • ((v:Plane) - (w:Plane))‖ ≤ ‖(v:Plane) - (w:Plane)‖) :
    ∃ v : LaunchBall, G v = y := by
  let H := fun v : LaunchBall => G v - x - (2:ℝ) • (v:Plane)
  have hh (v w : LaunchBall) : ‖H v-H w‖ ≤ ‖(v:Plane)-(w:Plane)‖ := by
    have he : H v-H w = G v-G w-(2:ℝ) • ((v:Plane)-(w:Plane)) := by
      unfold H
      rw [smul_sub]
      abel
    rw [he]
    exact hg v w
  have hH (v : LaunchBall) : ‖H v‖ ≤ 1 := by
    have hs : H origin = 0 := by simp [H,hz,show (origin:Plane) = 0 from rfl]
    have hb := hh v origin
    rw [hs,sub_zero,show (origin:Plane) = 0 from rfl,sub_zero] at hb
    exact hb.trans (launch_norm v)
  let F := fun v : LaunchBall => (1/2:ℝ) • (y-x-H v)
  have hF (v : LaunchBall) : F v ∈ closedBall (0:Plane) 1 := by
    rw [mem_closedBall,dist_zero_right]
    unfold F
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    linarith [norm_sub_le (y-x) (H v),hH v]
  let f := fun v : LaunchBall => (⟨F v,hF v⟩ : LaunchBall)
  letI : Nonempty LaunchBall := ⟨origin⟩
  letI : CompleteSpace LaunchBall := isClosed_closedBall.completeSpace_coe
  have hc : ContractingWith ⟨1/2,by norm_num⟩ f := by
    refine ⟨by change (1/2:ℝ) < 1; norm_num,?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro v w
    change dist (F v) (F w) ≤ (1/2:ℝ)*dist (v:Plane) (w:Plane)
    rw [dist_eq_norm,dist_eq_norm]
    unfold F
    rw [← smul_sub,sub_sub_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0:ℝ)<1/2),norm_sub_rev (H w)]
    exact mul_le_mul_of_nonneg_left (hh v w) (by norm_num)
  let v := ContractingWith.fixedPoint f hc
  have hfix : f v = v := hc.fixedPoint_isFixedPt
  have hv : F v = (v:Plane) := congrArg Subtype.val hfix
  have h₂ := congrArg (fun z : Plane => (2:ℝ) • z) hv
  change (2:ℝ) • ((1/2:ℝ) • (y-x-H v)) = (2:ℝ) • (v:Plane) at h₂
  rw [smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul] at h₂
  have he : y-x-H v = (y-G v) + (2:ℝ) • (v:Plane) := by unfold H; abel
  rw [he] at h₂
  exact ⟨v,(sub_eq_zero.mp (add_right_cancel
    (h₂.trans (zero_add _).symm))).symm⟩

def Launch (m : Plane → ℝ) (x : Plane) (v : LaunchBall)
    (X P : ℝ → Plane) (t : ℝ) : Prop :=
  solves m X P ∧ energy m X P 0 = 1 ∧ X 0 = x ∧ t ∈ Icc (0:ℝ) 2 ∧ t • P 0 = (v:Plane)

theorem launch_all {m : Plane → ℝ} {C : ℝ} (hm : Coefficient m C)
    (x : Plane) (hb : 1/2 ≤ m x) (v : LaunchBall) :
    ∃ X P : ℝ → Plane, ∃ t : ℝ, Launch m x v X P t := by
  by_cases hv : (v:Plane) = 0
  · obtain ⟨X,P,hx,h,he⟩ := unit_launch hm x
    exact ⟨X,P,0,h,he 0,hx,by constructor <;> norm_num,by rw [zero_smul,hv]⟩
  have hv' := norm_pos_iff.mpr hv
  let c := Real.sqrt (m x)
  have hc : 0 < c := Real.sqrt_pos.mpr (hm.pos x)
  have hc' : c^2 = m x := Real.sq_sqrt (hm.pos x).le
  let p := (c/‖(v:Plane)‖) • (v:Plane)
  have hp : ‖p‖^2 = m x := by
    unfold p
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),div_mul_cancel₀ _ hv'.ne']
    exact hc'
  obtain ⟨X,P,hx,hp',h,he⟩ := hamilton_exists hm x p hp
  refine ⟨X,P,‖(v:Plane)‖/c,h,he 0,hx,⟨by positivity,?_⟩,?_⟩
  · rw [div_le_iff₀ hc]
    nlinarith [launch_norm v]
  rw [hp']
  unfold p
  rw [smul_smul,show ‖(v:Plane)‖/c*(c/‖(v:Plane)‖) = 1 by field_simp,one_smul]

#print axioms launch_norm
#print axioms solve_displacement
#print axioms launch_all
end Helmholtz.Concentration.Virial
end
