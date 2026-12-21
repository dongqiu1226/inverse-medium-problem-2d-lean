import HourFGeometry

/-! Rigid covariance of the actual sampled disk wavefront set.
An arbitrary L² profile is pulled back on the plane, after zero extension.
No global propagation or smoothness of its zero extension is assumed. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Strip
open Helmholtz.Nontrapping (chart)

variable {r p i j a b : ℕ}

def tangent (r j b : ℕ) (z : ℂ) := shift r j b z - (jump r j b : ℂ)

theorem tangent_re (r j b : ℕ) (z : ℂ) : (tangent r j b z).re = z.re := by
  simp [tangent,shift_re]

theorem tangent_im (r j b : ℕ) (z : ℂ) :
    (tangent r j b z).im = ((-1:ℝ)^j * (-1)^b) * z.im := by
  simp [tangent,shift_im]

theorem sign_sq (j b : ℕ) : ((-1:ℝ)^j * (-1)^b)^2 = 1 := by
  rw [mul_pow,← pow_mul,← pow_mul,mul_comm j 2,mul_comm b 2,pow_mul,pow_mul]
  norm_num

theorem shift_dist (r j b : ℕ) (x y : ℂ) :
    dist (shift r j b x) (shift r j b y) = dist x y := by
  rw [dist_eq_norm,dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    shift_re,shift_im,add_sub_add_right_eq_sub,← mul_sub]
  rw [← pow_two (((-1:ℝ)^j * (-1)^b) * (x.im-y.im)),mul_pow,sign_sq,one_mul,pow_two]

theorem tangent_dist (r j b : ℕ) (x y : ℂ) :
    dist (tangent r j b x) (tangent r j b y) = dist x y := by
  rw [tangent,tangent,dist_eq_norm,sub_sub_sub_cancel_right,← dist_eq_norm,shift_dist]

theorem tangent_norm (r j b : ℕ) (x : ℂ) : ‖tangent r j b x‖ = ‖x‖ := by
  have h : tangent r j b 0 = 0 := by
    apply Complex.ext <;> simp [tangent_re,tangent_im]
  simpa only [h,dist_zero_right] using tangent_dist r j b x 0

theorem shift_smooth (r j b : ℕ) : ContDiff ℝ ∞ (shift r j b) := by
  have hm : ContDiff ℝ ∞ (move (spacing r)) :=
    Complex.conjCLE.contDiff.add contDiff_const
  have hb : ContDiff ℝ ∞ (back (spacing r)) :=
    Complex.conjCLE.contDiff.add contDiff_const
  have iter (f : ℂ → ℂ) (hf : ContDiff ℝ ∞ f) (m : ℕ) : ContDiff ℝ ∞ f^[m] := by
    induction m with
    | zero => exact contDiff_id
    | succ m ih =>
      rw [Function.iterate_succ]
      exact ih.comp hf
  exact (iter _ hm j).comp (iter _ hb b)

def shiftHomeo (r j b : ℕ) : ℂ ≃ₜ ℂ where
  toFun := shift r j b
  invFun := shift r b j
  left_inv := shift_cancel' r j b
  right_inv := shift_cancel' r b j
  continuous_toFun := (shift_smooth r j b).continuous
  continuous_invFun := (shift_smooth r b j).continuous

theorem shift_area (r j b : ℕ) : MeasurePreserving (shift r j b) volume volume :=
  ((move_area (spacing r)).iterate j).comp ((back_area (spacing r)).iterate b)

theorem shift_integral (r j b : ℕ) (g : ℂ → ℂ) :
    (∫ z, g (shift r j b z)) = ∫ z, g z :=
  (shift_area r j b).integral_comp (shiftHomeo r j b).measurableEmbedding g

theorem shift_inner (r j b : ℕ) (z ξ : ℂ) :
    inner ℝ (shift r j b z) (tangent r j b ξ) =
      inner ℝ z ξ + jump r j b * ξ.re := by
  have hf (x y : ℂ) : inner ℝ x y = x.re * y.re + x.im * y.im := by
    simp [Complex.inner] <;> ring
  rw [hf,hf,shift_re,shift_im,tangent_re,tangent_im,
    mul_mul_mul_comm ((-1:ℝ)^j * (-1)^b) z.im,← pow_two,sign_sq]
  ring

def planeProbe (φ : C(ℂ,ℝ)) (s : ℝ) (ξ z : ℂ) :=
  (φ z : ℂ) * Complex.exp (((inner ℝ z ξ / s : ℝ) : ℂ) * Complex.I)

theorem sample_integral (φ : C(ℂ,ℝ)) (s : ℝ) (ξ : ℂ) (u : Waves area) :
    sample φ s ξ u = ∫ z, inner ℂ (planeProbe φ s ξ z) (extendDisk u z) := by
  have hz : ∀ z ∉ Metric.closedBall (0:ℂ) 4,
      inner ℂ (planeProbe φ s ξ z) (extendDisk u z) = 0 := by
    intro z hz
    simp [extendDisk,hz]
  rw [sample,L2.inner_def,← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    ← coord_area,coord_embed.measurableEmbedding.integral_map]
  apply integral_congr_ae
  filter_upwards [embed_ae area (probe φ s ξ)] with x hx
  rw [hx,extend_at]
  rfl

def pullWindow (r j b : ℕ) (φ : C(ℂ,ℝ)) : C(ℂ,ℝ) :=
  ⟨φ ∘ shift r b j,φ.continuous.comp (shift_smooth _ _ _).continuous⟩

theorem aligned_integral (r j b : ℕ) (φ : C(ℂ,ℝ))
    (hφ : Function.support φ ⊆ Metric.closedBall (0:ℂ) 4)
    (s : ℝ) (ξ : ℂ) (u : Waves area) :
    sample φ s ξ (aligned (spacing r) j b u) =
      ∫ z, inner ℂ (planeProbe φ s ξ z) (extendDisk u (shift r j b z)) := by
  have hz : ∀ z ∉ Metric.closedBall (0:ℂ) 4,
      inner ℂ (planeProbe φ s ξ z) (extendDisk u (shift r j b z)) = 0 := by
    intro z hz
    have he : φ z = 0 := by by_contra he; exact hz (hφ he)
    simp [planeProbe,he]
  rw [sample,L2.inner_def,← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    ← coord_area,coord_embed.measurableEmbedding.integral_map]
  apply integral_congr_ae
  filter_upwards [embed_ae area (probe φ s ξ),
    lift_rep (spacing r) b (local_ae (spacing r) j u)] with x hx he
  rw [hx,aligned,he]
  rfl

theorem sample_covariant (r j b : ℕ) (φ : C(ℂ,ℝ))
    (hφ : Function.support φ ⊆ Metric.closedBall (0:ℂ) 4)
    (s : ℝ) (ξ : ℂ) (u : Waves area) :
    ‖sample φ s ξ (aligned (spacing r) j b u)‖ =
      ‖sample (pullWindow r j b φ) s (tangent r j b ξ) u‖ := by
  let c := Complex.exp (((jump r j b * ξ.re / s : ℝ) : ℂ) * Complex.I)
  have hc : ‖c‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hp (z : ℂ) :
      planeProbe (pullWindow r j b φ) s (tangent r j b ξ) (shift r j b z) =
        c • planeProbe φ s ξ z := by
    simp only [planeProbe,pullWindow,ContinuousMap.coe_mk,Function.comp_apply,
      shift_cancel',shift_inner,add_div,Complex.ofReal_add,add_mul,Complex.exp_add,
      smul_eq_mul,c]
    ring
  have he : sample (pullWindow r j b φ) s (tangent r j b ξ) u =
      conj c * sample φ s ξ (aligned (spacing r) j b u) := by
    rw [sample_integral,← shift_integral r j b,aligned_integral r j b φ hφ,
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    rw [hp,inner_smul_left] <;> rfl
  rw [he,norm_mul,RCLike.norm_conj,hc,one_mul]

variable {A : Op ℂ LocalOp} {t : ℕ → ℝ} {u v : ℕ → Waves area}

theorem mod_align (r j b : ℕ) (hu : Moderate t u) :
    Moderate t (fun m => aligned (spacing r) j b (u m)) := by
  obtain ⟨l,C,hC,h⟩ := hu
  exact ⟨l,C,hC,h.mono fun m hm => (aligned_bound _ _ _ _).trans hm⟩

theorem silent_align (r j b : ℕ) {x : ℂ × ℂ} (hx : ‖x.1‖ ≤ 1/2)
    (hs : silent t u (shift r j b x.1,tangent r j b x.2)) :
    silent t (fun m => aligned (spacing r) j b (u m)) x := by
  obtain ⟨d,hd,H⟩ := hs
  refine ⟨min d 1,lt_min hd zero_lt_one,?_⟩
  intro φ hφ _ hsup n
  have hsmall : Function.support φ ⊆ Metric.closedBall (0:ℂ) 4 := by
    intro z hz
    have hm := Metric.mem_ball.mp (hsup hz)
    rw [Metric.mem_closedBall,dist_zero_right]
    have hh := dist_triangle z x.1 0
    rw [dist_zero_right,dist_zero_right] at hh
    linarith [(lt_min_iff.mp hm).2]
  have hs' : Function.support (pullWindow r j b φ) ⊆ Metric.ball (shift r j b x.1) d := by
    intro z hz
    have hm := Metric.mem_ball.mp (hsup (show shift r b j z ∈ Function.support φ from hz))
    rw [← shift_dist r j b (shift r b j z) x.1,shift_cancel'] at hm
    rw [Metric.mem_ball]
    exact (lt_min_iff.mp hm).1
  have hc : HasCompactSupport (pullWindow r j b φ) :=
    (isCompact_closedBall (shift r j b x.1) d).of_isClosed_subset
      (isClosed_tsupport _) (closure_minimal (hs'.trans Metric.ball_subset_closedBall)
        Metric.isClosed_closedBall)
  obtain ⟨C,hC⟩ := H (pullWindow r j b φ) (hφ.comp (shift_smooth r b j)) hc hs' n
  refine ⟨C,?_⟩
  filter_upwards [hC] with m hm
  intro ξ hξ
  rw [sample_covariant r j b φ hsmall]
  apply hm
  rw [Metric.mem_ball,tangent_dist]
  exact (lt_min_iff.mp (Metric.mem_ball.mp hξ)).1

theorem wf_align (r j b : ℕ) (ht : ∀ m, 0 < t m) (ha : StrictAnti t)
    (hl : Tendsto t atTop (𝓝 0)) (hL : Localization A) (hu : Moderate t u)
    {x : ℂ × ℂ} (hx : ‖x.1‖ ≤ 1/2) (hx' : ‖shift r j b x.1‖ ≤ 1/2)
    (hw : x ∈ WF A t (fun m => aligned (spacing r) j b (u m))) :
    (shift r j b x.1,tangent r j b x.2) ∈ WF A t u := by
  by_contra hn
  have hs := (hL t ht ha hl u hu _ (show ‖shift r j b x.1‖ < 4 by linarith)).mp hn
  exact (hL t ht ha hl _ (mod_align r j b hu) x (by linarith)).mpr
    (silent_align r j b hx hs) hw

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end
