import WFB0Fixed
import WFB0Endpoint

/- Appendix B.2. The fixed point gives an actual shot at each parameter.
   Joint parameter regularity is kept separate from existence. -/
noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge.BVP
open Set Metric Filter Helmholtz.Concentration.Virial
open scoped Topology RealInnerProductSpace

variable {m : Plane → ℝ} {z y : Plane}

theorem fixed_unique (h : SmallField m) (hz : z ∈ K) (hy : y ∈ K)
    {a b : Ball} (ha : reset (rhs h hz hy a) = (a : Space))
    (hb : reset (rhs h hz hy b) = (b : Space)) : a = b := by
  have he : (a : Space) - b = reset (rhs h hz hy a - rhs h hz hy b) := by
    rw [← reset_sub,ha,hb]
  have hl := reset_le (rhs h hz hy a - rhs h hz hy b)
  rw [← he] at hl
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  linarith [rhs_change h hz hy a b,norm_nonneg ((a:Space) - b)]

theorem velocity_ode (h : SmallField m) (hz : z ∈ K) (hy : y ∈ K)
    (w : Ball) (hw : reset (rhs h hz hy w) = (w : Space)) (t : ℝ) (ht : t ∈ seg) :
    HasDerivAt (vel z y w) (accel m (pos z y w t) (vel z y w t)) t := by
  let f := rhs h hz hy w
  have he : (w : Space) = reset f := hw.symm
  have hd := ((anti_deriv f t).sub_const (mean (integ f))).const_add (y-z)
  have hv : f (cut t) = accel m (pos z y w t) (vel z y w t) := by
    rw [cut_eq (insideJ ht)]
    rfl
  rw [hv] at hd
  apply hd.congr_of_eventuallyEq
  have ht' : t ∈ Ioo (-1/32:ℝ) (33/32) :=
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  filter_upwards [isOpen_Ioo.mem_nhds ht'] with s hs
  change y-z + (w : Space) (cut s) = _
  rw [he,cut_eq (Ioo_subset_Icc_self hs)]
  rfl

theorem confined (h : SmallField m) {X V : ℝ → Plane}
    (dx : ∀ t, HasDerivAt X (V t) t)
    (dv : ∀ t ∈ seg, HasDerivAt V (accel m (X t) (V t)) t)
    (hu : MapsTo X seg U) (hx : X 0 ∈ K) (hy : X 1 ∈ K) : MapsTo X seg K := by
  let R := fun t => ‖X t‖^2
  let D := fun t => 2 * ⟪V t,X t⟫
  have dr (t : ℝ) : HasDerivAt R (D t) t := by
    have he : R = fun s => ⟪X s,X s⟫ :=
      funext fun s => (real_inner_self_eq_norm_sq _).symm
    rw [he]
    simpa only [D,real_inner_comm (X t),two_mul] using (dx t).inner ℝ (dx t)
  have dd (t : ℝ) (ht : t ∈ interior seg) :
      HasDerivAt D (2 * (⟪accel m (X t) (V t), X t⟫ + ‖V t‖^2)) t := by
    simpa only [D,real_inner_self_eq_norm_sq,add_comm] using
      ((dv t (interior_subset ht)).inner ℝ (dx t)).const_mul 2
  have hd : Differentiable ℝ R := fun t => (dr t).differentiableAt
  have he : deriv R = D := funext fun t => (dr t).deriv
  have hc : ConvexOn ℝ seg R := by
    apply convexOn_of_deriv2_nonneg (convex_Icc _ _) hd.continuous.continuousOn hd.differentiableOn
    · rw [he]
      exact fun t ht => (dd t ht).differentiableAt.differentiableWithinAt
    intro t ht
    change 0 ≤ deriv (deriv R) t
    rw [he,(dd t ht).deriv]
    have ht' := hu (interior_subset ht)
    have hx' : ‖X t‖ ≤ 1 := by
      have hh : ‖X t‖ < 1/2 := by simpa [U,mem_ball] using ht'
      linarith
    have ha : ‖accel m (X t) (V t)‖ ≤ ‖V t‖^2 := by
      refine (christ_le _ _ _).trans ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (norm_nonneg _) (by linarith [h.force_le ht'])) (norm_nonneg _)
    have hh := (abs_real_inner_le_norm (accel m (X t) (V t)) (X t)).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hx').trans ha)
    linarith [(abs_le.mp hh).1]
  intro t ht
  have h0 : ‖X 0‖ ≤ 1/3 := by simpa [K,mem_closedBall] using hx
  have h1 : ‖X 1‖ ≤ 1/3 := by simpa [K,mem_closedBall] using hy
  have hp : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have hh := hc.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    hp ht.1 (sub_add_cancel 1 t)
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add,R] at hh
  have hb := hh.trans (add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h0 2) hp)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2) ht.1))
  rw [← add_mul,sub_add_cancel,one_mul] at hb
  rw [K,mem_closedBall,dist_zero_right]
  nlinarith [norm_nonneg (X t)]

def momentum (m : Plane → ℝ) (z y : Plane) (w : Ball) (t : ℝ) :=
  m (pos z y w t) • vel z y w t

theorem fixed_shot (h : SmallField m) (hz : z ∈ K) (hy : y ∈ K)
    (w : Ball) (hw : reset (rhs h hz hy w) = (w : Space)) :
    pos z y w 0 = z ∧ pos z y w 1 = y ∧ Shot m (pos z y w) (momentum m z y w) := by
  let X := pos z y w
  let V := vel z y w
  have hx : X 0 = z := by simp [X,pos,chord,anti]
  have hy' : X 1 = y := by
    have ha : anti w 1 = 0 := by
      change mean w = 0
      rw [← hw, reset_mean]
    simp [X,pos,chord,ha]
    <;> abel
  have dx : ∀ t, HasDerivAt X (V t) t := pos_deriv z y w
  have dv := velocity_ode h hz hy w hw
  have hu : MapsTo X seg U := fun t ht => pos_inside hz hy w ⟨t,insideJ ht⟩
  have hc : ContDiff ℝ 1 X := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun t => (dx t).differentiableAt,?_⟩
    rw [show deriv X = V from funext fun t => (dx t).deriv]
    exact vel_cont z y w
  have hv (t : ℝ) (ht : t ∈ seg) : velocity X t = V t :=
    (dx t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
  have dm (t : ℝ) (ht : t ∈ seg) :=
    (h.diff _ (hu ht)).hasFDerivAt.comp_hasDerivAt t (dx t)
  refine ⟨hx,hy',⟨⟨hc.contDiffOn,rfl,rfl,confined h dx dv hu (by change X 0 ∈ K; rwa [hx]) (by change X 1 ∈ K; rwa [hy'])⟩,
    ?_,?_,?_,?_⟩⟩
  · intro t ht
    exact ((dm t ht).continuousAt.smul (vel_cont z y w).continuousAt).continuousWithinAt
  · intro t ht
    rw [hv t ht]
    exact vel_le hz hy w t
  · intro t ht
    rw [hv t ht]
    rfl
  · intro t ht
    have hi : t ∈ seg := Ioo_subset_Icc_self ht
    have hp : 0 < m (X t) := by linarith [h.pos _ (hu hi)]
    refine ⟨_,(dm t hi).smul (dv t hi),?_⟩
    intro b
    rw [hv t hi]
    change 2 * ⟪m (X t) • accel m (X t) (V t) + fderiv ℝ m (X t) (V t) • V t, b⟫ =
      fderiv ℝ m (X t) b * ‖V t‖^2
    simp only [accel,christ,inner_add_left,inner_sub_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq,real_inner_comm b (Virial.force m (X t)),Virial.force_inner]
    field_simp
    <;> ring

theorem pointwise_shot (h : SmallField m) (hz : z ∈ K) (hy : y ∈ K) :
    ∃ X P : ℝ → Plane, X 0 = z ∧ X 1 = y ∧ Shot m X P := by
  obtain ⟨w,hw⟩ := fixed_exists h hz hy
  exact ⟨_,_,fixed_shot h hz hy w hw⟩

end Helmholtz.Concentration.BTwo.Ge.BVP
end
