import WFB0Primitive
import WFB0Force

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge.BVP
open Set Metric
open scoped RealInnerProductSpace

abbrev Ball := ↥(closedBall (0:Space) (1/24))
def pos (z y : Plane) (w : Space) (t : ℝ) := chord z y t + anti w t
def vel (z y : Plane) (w : Space) (t : ℝ) := y - z + w (cut t)

theorem pos_deriv (z y : Plane) (w : Space) (t : ℝ) :
    HasDerivAt (pos z y w) (vel z y w t) t := by
  have hc : HasDerivAt (chord z y) (y-z) t := by
    simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const (y-z)).const_add z
  exact hc.add (anti_deriv w t)

theorem vel_cont (z y : Plane) (w : Space) : Continuous (vel z y w) :=
  continuous_const.add (w.continuous.comp cut_cont)

theorem ball_le (w : Ball) : ‖(w:Space)‖ ≤ 1/24 := by
  simpa only [mem_closedBall,dist_zero_right] using w.property

variable {m : Plane → ℝ} {z y : Plane}

theorem chord_bound (hz : z ∈ K) (hy : y ∈ K) (t : J) : ‖chord z y t‖ ≤ 3/8 := by
  have hz' : ‖z‖ ≤ 1/3 := by simpa [K,mem_closedBall] using hz
  have hy' : ‖y‖ ≤ 1/3 := by simpa [K,mem_closedBall] using hy
  have he : chord z y t = (1-(t:ℝ)) • z + (t:ℝ) • y := by
    rw [chord,smul_sub,sub_smul,one_smul]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  refine (add_le_add (mul_le_mul_of_nonneg_left hz' (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hy' (abs_nonneg _))).trans ?_
  rcases le_total (t:ℝ) 0 with h | h
  · rw [abs_of_nonpos h,abs_of_nonneg (by linarith : 0 ≤ 1-(t:ℝ))]
    linarith [t.property.1]
  rw [abs_of_nonneg h]
  rcases le_total (t:ℝ) 1 with h' | h'
  · rw [abs_of_nonneg (sub_nonneg.mpr h')]
    linarith
  rw [abs_of_nonpos (sub_nonpos.mpr h')]
  linarith [t.property.2]

theorem pos_inside (hz : z ∈ K) (hy : y ∈ K) (w : Ball) (t : J) :
    pos z y w t ∈ U := by
  rw [U,mem_ball,dist_zero_right]
  have hb : ‖anti w t‖ ≤ 2 * ‖(w:Space)‖ :=
    ((prim w).norm_coe_le_norm t).trans (prim_le _)
  unfold pos
  exact lt_of_le_of_lt (norm_add_le _ _) (by linarith [chord_bound hz hy t,ball_le w])

theorem vel_le (hz : z ∈ K) (hy : y ∈ K) (w : Ball) (t : ℝ) :
    ‖vel z y w t‖ ≤ 1 := by
  have hz' : ‖z‖ ≤ 1/3 := by simpa [K,mem_closedBall] using hz
  have hy' : ‖y‖ ≤ 1/3 := by simpa [K,mem_closedBall] using hy
  refine (norm_add_le _ _).trans ?_
  linarith [norm_sub_le y z,(w:Space).norm_coe_le_norm (cut t),ball_le w]

theorem Small_cont (h : SmallField m) (hz : z ∈ K) (hy : y ∈ K) (w : Ball) :
    Continuous (fun t : J => accel m (pos z y w t) (vel z y w t)) := by
  have hc : Continuous (pos z y w) := continuous_iff_continuousAt.mpr
    fun t => (pos_deriv z y w t).continuousAt
  have hc' : Continuous (fun t : J => pos z y w t) := hc.comp continuous_subtype_val
  have hv : Continuous (fun t : J => vel z y w t) := (vel_cont z y w).comp continuous_subtype_val
  have hg : Continuous (fun t : J => Virial.force m (pos z y w t)) := by
    rw [continuous_iff_continuousAt]
    intro t
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hc'.continuousAt (x:=t)) ε hε
    refine ⟨δ,hδ,?_⟩
    intro s hs
    have hh := hd hs
    rw [dist_eq_norm] at hh ⊢
    exact (h.force_change (pos_inside hz hy w s) (pos_inside hz hy w t)).trans_lt (by
      change ‖pos z y w s - pos z y w t‖ < ε at hh
      linarith)
  exact (((hv.inner (𝕜:=ℝ) hv).div_const 2).smul hg).sub ((hv.inner (𝕜:=ℝ) hg).smul hv)

def rhs (h : SmallField m) (hz : z ∈ K) (hy : y ∈ K) (w : Ball) : Space :=
  ⟨_,Small_cont h hz hy w⟩

theorem rhs_le (h : SmallField m) (hz : z ∈ K) (hy : y ∈ K) (w : Ball) :
    ‖rhs h hz hy w‖ ≤ 1/256 := by
  apply ((rhs h hz hy w).norm_le (by norm_num)).mpr
  exact fun t => h.accel_le (pos_inside hz hy w t) (vel_le hz hy w t)

theorem rhs_change (h : SmallField m) (hz : z ∈ K) (hy : y ∈ K) (a b : Ball) :
    ‖rhs h hz hy a - rhs h hz hy b‖ ≤ 3 * ‖(a:Space)-b‖ / 128 := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  have hp : ‖pos z y a t - pos z y b t‖ ≤ 2 * ‖(a:Space)-b‖ := by
    unfold pos
    rw [add_sub_add_left_eq_sub]
    have hh := ((integ ((a:Space)-b)).norm_coe_le_norm t).trans (prim_le _)
    rw [map_sub] at hh
    exact hh
  have hv : ‖vel z y a t - vel z y b t‖ ≤ ‖(a:Space)-b‖ := by
    unfold vel
    rw [add_sub_add_left_eq_sub]
    exact ((a:Space)-b).norm_coe_le_norm _
  refine (h.accel_change (pos_inside hz hy a t) (pos_inside hz hy b t)
    (vel_le hz hy a t) (vel_le hz hy b t)).trans ?_
  linarith

theorem fixed_exists (h : SmallField m) (hz : z ∈ K) (hy : y ∈ K) :
    ∃ w : Ball, reset (rhs h hz hy w) = (w:Space) := by
  let F := fun w : Ball => reset (rhs h hz hy w)
  have hb (w : Ball) : F w ∈ closedBall (0:Space) (1/24) := by
    rw [mem_closedBall,dist_zero_right]
    exact (reset_le _).trans (by linarith [rhs_le h hz hy w])
  let f := fun w : Ball => (⟨F w,hb w⟩ : Ball)
  letI : Nonempty Ball := ⟨⟨0,mem_closedBall_self (by norm_num)⟩⟩
  letI : CompleteSpace Ball := isClosed_closedBall.completeSpace_coe
  have hc : ContractingWith ⟨1/8,by norm_num⟩ f := by
    refine ⟨by change (1/8:ℝ) < 1; norm_num,?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro a b
    change dist (F a) (F b) ≤ (1/8:ℝ)*dist (a:Space) (b:Space)
    unfold F
    rw [dist_eq_norm,dist_eq_norm,reset_sub]
    exact (reset_le _).trans (by linarith [rhs_change h hz hy a b,norm_nonneg ((a:Space)-b)])
  exact ⟨ContractingWith.fixedPoint f hc,congrArg Subtype.val hc.fixedPoint_isFixedPt⟩

#print axioms pos_deriv
#print axioms vel_cont
#print axioms ball_le
#print axioms chord_bound
#print axioms pos_inside
#print axioms vel_le
#print axioms Small_cont
#print axioms rhs_le
#print axioms rhs_change
#print axioms fixed_exists
end Helmholtz.Concentration.BTwo.Ge.BVP
end
