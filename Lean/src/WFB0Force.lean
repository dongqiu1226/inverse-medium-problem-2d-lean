import P1AffineEndpoint
import MomentumClip
import GeMetricWindow

/- Appendix B.2. Bounds in the whole open disk of definition, so that
one can work on a fixed ball of perturbed chords before proving confinement. -/
noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Set Metric Helmholtz.Concentration.Virial
open scoped RealInnerProductSpace

def christ (g v w : Plane) := (⟪v,w⟫ / 2) • g - ⟪v,g⟫ • w

def accel (m : Plane → ℝ) (x v : Plane) := christ (Virial.force m x) v v

theorem christ_le (g v w : Plane) : ‖christ g v w‖ ≤ 2 * ‖g‖ * ‖v‖ * ‖w‖ := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [mul_le_mul_of_nonneg_right (abs_real_inner_le_norm v w) (norm_nonneg g),
    mul_le_mul_of_nonneg_right (abs_real_inner_le_norm v g) (norm_nonneg w),
    mul_nonneg (mul_nonneg (norm_nonneg g) (norm_nonneg v)) (norm_nonneg w)]

theorem christ_change (g h v w : Plane) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖christ g v v - christ h w w‖ ≤ 2 * ‖g-h‖ + 4 * ‖h‖ * ‖v-w‖ := by
  have he : christ g v v - christ h w w =
      christ (g-h) v v + christ h (v-w) v + christ h w (v-w) := by
    unfold christ
    simp only [inner_sub_left,inner_sub_right,sub_div,sub_smul,smul_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  have a := (norm_add_le (christ (g-h) v v) (christ h (v-w) v)).trans
    (add_le_add (christ_le _ _ _) (christ_le _ _ _))
  refine (add_le_add a (christ_le _ _ _)).trans ?_
  have h1 := mul_le_of_le_one_right (show 0 ≤ 2 * ‖g-h‖ * ‖v‖ by positivity) hv
  have h2 := mul_le_of_le_one_right (show 0 ≤ 2 * ‖g-h‖ by positivity) hv
  have h3 := mul_le_of_le_one_right (show 0 ≤ 2 * ‖h‖ * ‖v-w‖ by positivity) hv
  have h4 := mul_le_of_le_one_right (show 0 ≤ 2 * ‖h‖ * ‖v-w‖ by positivity) hw
  linarith only [h1,h2,h3,h4]

structure SmallField (m : Plane → ℝ) : Prop where
  diff : ∀ x ∈ U, DifferentiableAt ℝ m x
  pos : ∀ x ∈ U, 1/2 ≤ m x
  grad : ∀ x ∈ U, ‖fderiv ℝ m x‖ ≤ 1/1024
  lip : ∀ x ∈ U, ∀ y ∈ U, |m x - m y| ≤ ‖x-y‖ / 1024
  lipD : ∀ x ∈ U, ∀ y ∈ U, ‖fderiv ℝ m x - fderiv ℝ m y‖ ≤ ‖x-y‖ / 1024

theorem NearFlat.small {M : MetricFamily} {r : ℕ} (hr : 2 ≤ r)
    (hf : NearFlat (1/1024) M) (hM : WindowC (r+1) M)
    {u : ℝ} (hu : u ∈ Window) : SmallField (familyAt M u) := by
  let m := familyAt M u
  have hc (x : Plane) (hx : x ∈ U) : NearC 2 m x :=
    ((hM _ hx _ hu).mono (show 2 ≤ r+1 by omega)).comp
      (f := fun z : Plane => (z,u)) (NearC.of_contDiff (contDiff_id.prodMk contDiff_const) _)
  have hm (x : Plane) (hx : x ∈ U) := (hc x hx).diff (by decide)
  have hd (x : Plane) (hx : x ∈ U) : DifferentiableAt ℝ (fderiv ℝ m) x := by
    have h : ContDiffAt ℝ 1 (fderiv ℝ m) x := (hc x hx).at_point.fderiv_right (by norm_num)
    exact h.differentiableAt one_ne_zero
  have hb (x : Plane) (hx : x ∈ U) : ‖fderiv ℝ m x‖ ≤ 1/1024 := by
    have ha := hf u hu x hx 1 (by decide)
    rw [norm_iteratedFDeriv_one,fderiv_sub_const] at ha
    exact ha
  have hb' (x : Plane) (hx : x ∈ U) : ‖fderiv ℝ (fderiv ℝ m) x‖ ≤ 1/1024 := by
    have he : fderiv ℝ (fun y => M y u - 1) = fderiv ℝ m :=
      funext fun _ => fderiv_sub_const _
    rw [← norm_iteratedFDeriv_one,← he,norm_iteratedFDeriv_fderiv]
    exact hf u hu x hx 2 le_rfl
  have cv : Convex ℝ U := convex_ball _ _
  refine ⟨hm,fun x hx => (hf.pinched (by norm_num) hu hx).1,hb,?_,?_⟩
  · intro x hx y hy
    have h := cv.norm_image_sub_le_of_norm_fderiv_le hm hb hy hx
    rw [Real.norm_eq_abs] at h
    exact h.trans (by apply le_of_eq; ring)
  · intro x hx y hy
    exact (cv.norm_image_sub_le_of_norm_fderiv_le hd hb' hy hx).trans (by apply le_of_eq; ring)

variable {m : Plane → ℝ} {x y v w : Plane}

theorem SmallField.force_le (h : SmallField m) (hx : x ∈ U) :
    ‖Virial.force m x‖ ≤ 1/512 := by
  have hp : 0 < m x := by linarith [h.pos x hx]
  rw [Virial.force,riesz,LinearIsometryEquiv.norm_map,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by positivity),one_div,inv_mul_le_iff₀ hp]
  linarith [h.pos x hx,h.grad x hx]

theorem SmallField.force_change (h : SmallField m) (hx : x ∈ U) (hy : y ∈ U) :
    ‖Virial.force m x - Virial.force m y‖ ≤ ‖x-y‖ / 256 := by
  have hp : 0 < m x := by linarith [h.pos x hx]
  have hp' : 0 < m y := by linarith [h.pos y hy]
  have he (z : Plane) (hz : 0 < m z) : m z • Virial.force m z = riesz (fderiv ℝ m z) := by
    unfold Virial.force riesz
    rw [map_smul,smul_smul,mul_one_div_cancel hz.ne',one_smul]
  have hi : m x • (Virial.force m x - Virial.force m y) =
      (riesz (fderiv ℝ m x) - riesz (fderiv ℝ m y)) - (m x - m y) • Virial.force m y := by
    rw [smul_sub,sub_smul,he x hp,he y hp']
    abel
  have hs := norm_sub_le (riesz (fderiv ℝ m x) - riesz (fderiv ℝ m y)) ((m x-m y) • Virial.force m y)
  rw [← hi,norm_smul,Real.norm_eq_abs,abs_of_pos hp,riesz_dist,norm_smul,Real.norm_eq_abs] at hs
  linarith only [hs,h.lipD x hx y hy,h.lip x hx y hy,
    mul_le_of_le_one_right (abs_nonneg (m x-m y)) ((h.force_le hy).trans (by norm_num)),
    mul_le_mul_of_nonneg_right (h.pos x hx) (norm_nonneg (Virial.force m x - Virial.force m y))]

theorem SmallField.accel_le (h : SmallField m) (hx : x ∈ U) (hv : ‖v‖ ≤ 1) :
    ‖accel m x v‖ ≤ 1/256 := by
  refine (christ_le _ _ _).trans ?_
  refine (mul_le_of_le_one_right (by positivity) hv).trans ?_
  exact (mul_le_of_le_one_right (by positivity) hv).trans (by linarith [h.force_le hx])

theorem SmallField.accel_change (h : SmallField m) (hx : x ∈ U) (hy : y ∈ U)
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖accel m x v - accel m y w‖ ≤ (‖x-y‖ + ‖v-w‖) / 128 := by
  refine (christ_change _ _ _ _ hv hw).trans ?_
  linarith only [h.force_change hx hy,mul_le_mul_of_nonneg_right (h.force_le hy) (norm_nonneg (v-w))]

#print axioms christ_le
#print axioms christ_change
#print axioms NearFlat.small
#print axioms SmallField.force_le
#print axioms SmallField.force_change
#print axioms SmallField.accel_le
#print axioms SmallField.accel_change
end Helmholtz.Concentration.BTwo.Ge
end
