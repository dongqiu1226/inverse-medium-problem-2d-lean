import NextA3Means

/-! The interior estimate for continuous distributional solutions of
−Δu=f on a planar disk. The comparison is performed on [s,r/4] before
letting s tend to zero, so no derivative at radius zero is assumed. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Elliptic
open Set Filter MeasureTheory Metric
open scoped Real Topology ContDiff
namespace Poisson

variable {t r A B L D : ℝ} {x y : Plane} {u f : Plane → ℂ}

theorem terminal (hl : Cost density L) (hu : Continuous u) (hr : 0 < r)
    (hy : ‖y-x‖ ≤ r/2) (hA : 0 ≤ A) (ha : ∀ z ∈ ball x r, ‖u z‖ ≤ A) :
    ‖avg u y (r/4) - avg u x (r/4)‖ ≤ 4*A*L/r*‖y-x‖ := by
  have ht : 0 < r/4 := by positivity
  rw [avg_eq,avg_eq,← mul_sub,norm_mul,norm_inv,norm_pow,Complex.norm_of_nonneg ht.le]
  refine (mul_le_mul_of_nonneg_left (hl hu hr hy ht le_rfl hA ha) (by positivity)).trans_eq ?_
  field_simp <;> ring

theorem variation (hd' : Cost primitive D) (hu : Continuous u) (hf : Continuous f)
    (h : PoissonOn x r u f) (hr : 0 < r) (hy : ‖y-x‖ ≤ r/2)
    (hB : 0 ≤ B) (hb : ∀ z ∈ ball x r, ‖f z‖ ≤ B)
    (ht : 0 < t) (hs : t ≤ r/4) :
    ∃ w : ℂ, HasDerivAt (fun s => avg u y s - avg u x s) w t ∧
      ‖w‖ ≤ B*D/2*‖y-x‖ := by
  have hx : ‖x-x‖ ≤ r/2 := by simpa using (half_pos hr).le
  refine ⟨_,(avg_lap hu hf h hr hy ht hs).sub (avg_lap hu hf h hr hx ht hs),?_⟩
  rw [← mul_sub,norm_mul,norm_inv,norm_mul,Complex.norm_of_nonneg ht.le]
  have he : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [he]
  refine (mul_le_mul_of_nonneg_left (hd' hf hr hy ht hs hB hb) (by positivity)).trans_eq ?_
  field_simp <;> ring

theorem increments (hl : Cost density L) (hd' : Cost primitive D) (hD : 0 ≤ D)
    (hu : Continuous u) (hf : Continuous f) (h : PoissonOn x r u f) (hr : 0 < r)
    (hy : ‖y-x‖ ≤ r/2) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ z ∈ ball x r, ‖u z‖ ≤ A) (hb : ∀ z ∈ ball x r, ‖f z‖ ≤ B) :
    ‖u y-u x‖*mass ≤ (4*A*L/r+r*B*D/8)*‖y-x‖ := by
  let g := fun s => avg u y s - avg u x s
  let M := B*D/2*‖y-x‖
  have hM : 0 ≤ M := by unfold M; positivity
  have lim := ((avg_limit hu y).sub (avg_limit hu x)).norm
  rw [← sub_mul,norm_mul,Complex.norm_of_nonneg mass_pos.le] at lim
  refine le_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (by positivity : (0:ℝ) < r/4))] with s hs ht
  have hs' : 0 < s := hs
  have ht' : s ≤ r/4 := le_of_lt ht
  have estimates (v : ℝ) (hv : v ∈ Icc s (r/4)) :
      DifferentiableAt ℝ g v ∧ ‖deriv g v‖ ≤ M := by
    obtain ⟨w,hw,hb'⟩ := variation hd' hu hf h hr hy hB hb (hs'.trans_le hv.1) hv.2
    exact ⟨hw.differentiableAt,by rw [show deriv g v = w from hw.deriv]; exact hb'⟩
  have hm := (convex_Icc s (r/4)).norm_image_sub_le_of_norm_deriv_le
    (f := g) (C := M) (fun v hv => (estimates v hv).1) (fun v hv => (estimates v hv).2)
    (right_mem_Icc.mpr ht') (left_mem_Icc.mpr ht')
  rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr ht')] at hm
  change ‖g s‖ ≤ _
  calc
    ‖g s‖ ≤ ‖g s-g (r/4)‖ + ‖g (r/4)‖ := norm_le_norm_sub_add _ _
    _ ≤ M*(r/4) + 4*A*L/r*‖y-x‖ :=
      add_le_add (hm.trans (mul_le_mul_of_nonneg_left (by linarith) hM))
        (terminal hl hu hr hy hA ha)
    _ = _ := by unfold M; ring

end Poisson

open Poisson in
theorem poisson_gradient : ∃ G : ℝ, 0 ≤ G ∧ PoissonGradient G := by
  obtain ⟨L,hL,hl⟩ := hd.cost
  obtain ⟨D,hD,hD'⟩ := hp.cost
  have hm := mass_pos
  refine ⟨(4*L+D)/mass,by positivity,?_⟩
  intro x r hr u f hu hf h A B hA hB ha hb y hy
  have hh := increments hl hD' hD hu hf h hr hy hA hB ha hb
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hm]
  calc
    _ = r * (‖u y-u x‖*mass) := by ring
    _ ≤ r * ((4*A*L/r+r*B*D/8)*‖y-x‖) := mul_le_mul_of_nonneg_left hh hr.le
    _ = (4*L*A+D/8*(r^2*B))*‖y-x‖ := by field_simp <;> ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) hA)
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
#print axioms poisson_gradient
end Helmholtz.Nontrapping.ShellGain.Elliptic
end
