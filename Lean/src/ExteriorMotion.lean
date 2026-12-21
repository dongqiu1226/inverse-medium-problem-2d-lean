import HamiltonStability

/- Outside the physical support the motion is straight. A positive
interior maximum of the radial excess would contradict the strict
midpoint inequality for that short line segment. This rules out a
return to a closed ball even for tangential crossings. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Virial

variable {m : Plane → ℝ} {X P : ℝ → Plane} {C R : ℝ}

def flatOutside (m : Plane → ℝ) (R : ℝ) : Prop :=
  ∀ z : Plane, R < ‖z‖ → m z = 1

theorem flatOutside.deriv (hf : flatOutside m R) {z : Plane} (hz : R < ‖z‖) :
    fderiv ℝ m z = 0 := by
  have he : m =ᶠ[𝓝 z] (fun _ => (1:ℝ)) := by
    have h : IsOpen {y : Plane | R < ‖y‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [h.mem_nhds hz] with y hy using hf y hy
  rw [he.fderiv_eq]
  simp

theorem exterior_derivative (hf : flatOutside m R) (h : solves m X P)
    {s : ℝ} (hs : R < ‖X s‖) :
    HasDerivAt X ((2:ℝ) • P s) s ∧ HasDerivAt P 0 s := by
  obtain ⟨hx,v,hv,hw⟩ := h s
  rw [hf _ hs,div_one] at hx
  have hh := hw v
  rw [hf.deriv hs,ContinuousLinearMap.zero_apply,mul_zero,real_inner_self_eq_norm_sq] at hh
  have he : v = 0 := norm_eq_zero.mp (by nlinarith)
  exact ⟨hx,he ▸ hv⟩

theorem flat_on_ball {f : ℝ → Plane} {r t : ℝ} (hr : 0 < r)
    (h : ∀ s ∈ ball t r, HasDerivAt f 0 s) {u : ℝ} (hu : u ∈ ball t r) :
    f u = f t := by
  have hd (s : ℝ) (hs : s ∈ ball t r) : DifferentiableAt ℝ f s :=
    (h s hs).differentiableAt
  have hn (s : ℝ) (hs : s ∈ ball t r) : ‖deriv f s‖ ≤ 0 := by
    rw [(h s hs).deriv,norm_zero]
  have he := (convex_ball t r).norm_image_sub_le_of_norm_deriv_le
    hd hn (mem_ball_self hr) hu
  simpa [sub_eq_zero] using he

theorem exterior_segment (hf : flatOutside m R) (h : solves m X P)
    {t r : ℝ} (hr : 0 < r) (hb : ∀ s ∈ ball t r, R < ‖X s‖)
    {u : ℝ} (hu : u ∈ ball t r) : X u = X t + (2*(u-t)) • P t := by
  have hp (s : ℝ) (hs : s ∈ ball t r) : P s = P t :=
    flat_on_ball hr (fun y hy => (exterior_derivative hf h (hb y hy)).2) hs
  let g := fun s : ℝ => X s - (2*(s-t)) • P t
  have hg (s : ℝ) (hs : s ∈ ball t r) : HasDerivAt g 0 s := by
    have hx := (exterior_derivative hf h (hb s hs)).1
    rw [hp s hs] at hx
    have hl : HasDerivAt (fun y => (2*(y-t)) • P t) ((2:ℝ) • P t) s := by
      simpa using ((((hasDerivAt_id' s).sub_const t).const_mul 2).smul_const (P t))
    have hd := hx.sub hl
    rw [sub_self] at hd
    exact hd
  have he := flat_on_ball hr hg hu
  simp only [g,sub_self,mul_zero,zero_smul,sub_zero] at he
  exact sub_eq_iff_eq_add.mp he

theorem norm_parallelogram (x y : Plane) :
    ‖x+y‖^2 + ‖x-y‖^2 = 2*‖x‖^2 + 2*‖y‖^2 := by
  simp only [← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,
    inner_sub_left,inner_sub_right]
  ring

theorem ball_segment (hm : Coefficient m C) (hf : flatOutside m R)
    (h : solves m X P) (he : energy m X P 0 = 1)
    {a b : ℝ} (ha : ‖X a‖ ≤ R) (hb : ‖X b‖ ≤ R) :
    ∀ u ∈ Icc a b, ‖X u‖ ≤ R := by
  intro u hu
  by_contra! hbad
  have hx : Continuous X := continuous_iff_continuousAt.mpr fun s => (h s).1.continuousAt
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨u,hu⟩ hx.norm.continuousOn
  have hhi : R < ‖X t‖ := hbad.trans_le (hmax hu)
  have hl : a < t := ht.1.lt_of_ne (by intro e; rw [← e] at hhi; linarith)
  have hr : t < b := ht.2.lt_of_ne (by intro e; rw [e] at hhi; linarith)
  have ho : IsOpen {s : ℝ | R < ‖X s‖} := isOpen_lt continuous_const hx.norm
  obtain ⟨r,hr',hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (Icc_mem_nhds hl hr) (ho.mem_nhds hhi))
  have hlocal (s : ℝ) (hs : s ∈ ball t r) := (hsub hs).2
  have hp : t+r/2 ∈ ball t r := by
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith
  have hn : t-r/2 ∈ ball t r := by
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith
  have hu' : ‖X (t+r/2)‖ ≤ ‖X t‖ := hmax (hsub hp).1
  have hv' : ‖X (t-r/2)‖ ≤ ‖X t‖ := hmax (hsub hn).1
  rw [exterior_segment hf h hr' hlocal hp,show 2*(t+r/2-t) = r by ring] at hu'
  rw [exterior_segment hf h hr' hlocal hn,show 2*(t-r/2-t) = -r by ring,
    neg_smul,← sub_eq_add_neg] at hv'
  have hu₂ := pow_le_pow_left₀ (norm_nonneg _) hu' 2
  have hv₂ := pow_le_pow_left₀ (norm_nonneg _) hv' 2
  have hq := norm_parallelogram (X t) (r • P t)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr',mul_pow,
    momentum_square hm.diff hm.pos h he t,hf _ hhi] at hq
  nlinarith [sq_pos_of_pos hr']

#print axioms flatOutside.deriv
#print axioms exterior_derivative
#print axioms flat_on_ball
#print axioms exterior_segment
#print axioms norm_parallelogram
#print axioms ball_segment
end Helmholtz.Concentration.Virial
end
