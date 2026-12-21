import LoopDefect

/-!
Appendix A. First variation of half-length for the conformal metric
m dx². The material parameter is u, the Hamilton parameter is s=P(t)u.
The tangential reparametrization speed is unrestricted. We differentiate
the speed identity at fixed u, then integrate over one period in s.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening

abbrev Family := ℝ → ℝ → Plane

def position (P : ℝ → ℝ) (X : Family) (u t : ℝ) := X t (P t*u)

def materialTangent (m : Plane → ℝ) (P : ℝ → ℝ) (X p : Family) (u t : ℝ) :=
  (2*P t / m (position P X u t)) • p t (P t*u)

def bend (m : Plane → ℝ) (x f : Plane) : ℝ := ‖f‖^2 / (4*m x)

/-- Local smoothness and the normal-speed equation at one flow time.
U is the derivative of the material velocity in Hamilton time.
No evolution equation for the length is assumed. -/
structure Motion (m : Plane → ℝ) (R : ℝ) (P : ℝ → ℝ) (X p : Family)
    (t : ℝ) (F V U : ℝ → Plane) : Prop where
  loop : Loop m R (P t) (X t) (p t) F
  shell : ∀ᶠ a in 𝓝 t, ∀ s, ‖p a s‖^2 = m (X a s)
  dpTime : DifferentiableAt ℝ P t
  dxTime : ∀ u, HasDerivAt (position P X u) (V (P t*u)) t
  tangentTime : ∀ u, HasDerivAt (materialTangent m P X p u) (P t • U (P t*u)) t
  dv : ∀ s, HasDerivAt V (U s) s
  seam : p t (P t) = p t 0 ∧ V (P t) = V 0
  speed : ∀ s, ∃ a : ℝ, V s = (1/(2*m (X t s))) • F s + a • p t s

variable {m : Plane → ℝ} {R C t : ℝ} {P : ℝ → ℝ} {X p : Family} {F V U : ℝ → Plane}

theorem velocity_square {Y : ℝ → Plane} {v : Plane} {s : ℝ} (h : HasDerivAt Y v s) :
    HasDerivAt (fun z => ‖Y z‖^2) (2*inner ℝ (Y s) v) s := by
  have h₀ := h.inner ℝ h
  simp only [real_inner_self_eq_norm_sq, real_inner_comm (Y s) v, ← two_mul] at h₀
  exact h₀

theorem loop_normal (hm : Coefficient m C) {L : ℝ} {Y q : ℝ → Plane}
    (g : Loop m R L Y q F) (s : ℝ) : inner ℝ (q s) (F s) = 0 := by
  have hv := velocity_square (g.dp s)
  have hy := (hm.diff _).hasFDerivAt.comp_hasDerivAt s (g.dx s)
  have he : HasDerivAt (fun a => ‖q a‖^2)
      (fderiv ℝ m (Y s) ((2/m (Y s)) • q s)) s := by
    simpa only [Function.comp_def, g.shell] using hy
  have hi := hv.unique he
  simp only [inner_add_left, inner_add_right, map_smul, smul_eq_mul] at hi
  have h₀ := force_inner m (Y s) (q s)
  rw [div_eq_mul_inv] at h₀
  simp only [div_eq_mul_inv] at hi
  linarith

theorem Motion.normal_speed (a : Motion m R P X p t F V U) (hm : Coefficient m C) (s : ℝ) :
    inner ℝ (V s) (F s) = 2*bend m (X t s) (F s) := by
  obtain ⟨b,hb⟩ := a.speed s
  rw [hb, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, loop_normal hm a.loop, mul_zero, add_zero, bend]
  ring

theorem Motion.metric_speed (a : Motion m R P X p t F V U) (hm : Coefficient m C) (u : ℝ) :
    (fun z => m (position P X u z) * ‖materialTangent m P X p u z‖^2)
      =ᶠ[𝓝 t] fun z => 4 * (P z)^2 := by
  filter_upwards [a.shell] with z hz
  have hp := hm.pos (position P X u z)
  rw [materialTangent, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hz]
  change m (position P X u z) * (_ * m (position P X u z)) = _
  field_simp
  <;> ring

theorem stretch_algebra {L q b w r : ℝ} (hl : 0 < L) (hq : 0 < q)
    (h : b*((2*L/q)^2*q) + q*(2*(2*L/q*(L*w))) = 4*(2*L*r)) :
    1/q*b + w = 2*r/L := by
  apply mul_left_cancel₀ (show 4*L^2 ≠ 0 by positivity)
  calc
    _ = b*((2*L/q)^2*q) + q*(2*(2*L/q*(L*w))) := by field_simp; ring
    _ = _ := h
    _ = _ := by field_simp <;> ring

theorem Motion.stretch (a : Motion m R P X p t F V U) (hm : Coefficient m C) (s : ℝ) :
    1/m (X t s) * fderiv ℝ m (X t s) (V s) +
      inner ℝ (p t s) (U s) = 2*deriv P t / P t := by
  let u := s / P t
  have hp := a.loop.period
  have hu : P t*u = s := by dsimp [u]; field_simp
  have hm' := (hm.diff _).hasFDerivAt.comp_hasDerivAt t (a.dxTime u)
  have h₀ := hm'.mul (velocity_square (a.tangentTime u))
  have h₁ := (a.dpTime.hasDerivAt.pow 2).const_mul 4
  have he := (h₀.congr_of_eventuallyEq (a.metric_speed hm u).symm).unique h₁
  simp only [Function.comp_def, materialTangent, position, hu, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, a.loop.shell, real_inner_smul_left, real_inner_smul_right,
    Nat.cast_ofNat, Nat.reduceSub, pow_one] at he
  apply stretch_algebra hp (hm.pos (X t s))
  linarith only [he]

theorem Motion.tangent_flux (a : Motion m R P X p t F V U) (hm : Coefficient m C)
    (s : ℝ) : HasDerivAt (fun r => inner ℝ (p t r) (V r))
      (2*deriv P t/P t + 2*bend m (X t s) (F s)) s := by
  have hf := force_inner m (X t s) (V s)
  have hn := a.normal_speed hm s
  have hs := a.stretch hm s
  convert! (a.loop.dp s).inner ℝ (a.dv s) using 1
  rw [inner_add_left, real_inner_comm (V s) (force m (X t s)), real_inner_comm (V s) (F s)]
  linarith

/-- C. Differentiating P recovers the full integral of curvature
squared. Only the seam cancels the tangential flux. -/
theorem Motion.first_variation (a : Motion m R P X p t F V U) (hm : Coefficient m C) :
    deriv P t = -(∫ s in (0:ℝ)..P t, bend m (X t s) (F s)) := by
  have hc : Continuous (fun s => bend m (X t s) (F s)) :=
    (a.loop.cont.norm.pow 2).div
      (continuous_const.mul (hm.diff.continuous.comp a.loop.position))
      (fun s => mul_ne_zero (by norm_num) (hm.pos _).ne')
  have hi := hc.intervalIntegrable (μ := volume) 0 (P t)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => a.tangent_flux hm s)
    (intervalIntegrable_const.add (hi.const_mul 2))
  have hp := a.loop.period
  rw [a.seam.1, a.seam.2, sub_self, intervalIntegral.integral_add
    intervalIntegrable_const (hi.const_mul 2), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    show P t * (2*deriv P t/P t) = 2*deriv P t by field_simp] at he
  linarith

theorem Motion.dissipation (a : Motion m R P X p t F V U) (hm : Coefficient m C)
    {d : ℝ} (hd : 0 < d) (hg : d ≤ ∫ s in (0:ℝ)..P t, ‖F s‖) :
    d^2 ≤ -4*C*P t*deriv P t := by
  have hp := a.loop.period
  have hc : Continuous (fun s => bend m (X t s) (F s)) :=
    (a.loop.cont.norm.pow 2).div
      (continuous_const.mul (hm.diff.continuous.comp a.loop.position))
      (fun s => mul_ne_zero (by norm_num) (hm.pos _).ne')
  have hf := a.loop.cont.norm
  have he : (∫ s in (0:ℝ)..P t, ‖F s‖^2) ≤
      ∫ s in (0:ℝ)..P t, 4*C*bend m (X t s) (F s) := by
    refine intervalIntegral.integral_mono_on hp.le ((hf.pow 2).intervalIntegrable _ _)
      ((hc.intervalIntegrable _ _).const_mul _) ?_
    intro s _
    have hq := hm.pos (X t s)
    rw [bend, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (hm.upper (X t s)) (sq_nonneg ‖F s‖)]
  rw [intervalIntegral.integral_const_mul] at he
  rw [a.first_variation hm]
  have hj := (pow_le_pow_left₀ hd.le hg 2).trans (period_cauchy hf hp)
  linarith [mul_le_mul_of_nonneg_left he hp.le]

#print axioms velocity_square
#print axioms loop_normal
#print axioms Motion.normal_speed
#print axioms Motion.metric_speed
#print axioms stretch_algebra
#print axioms Motion.stretch
#print axioms Motion.tangent_flux
#print axioms Motion.first_variation
#print axioms Motion.dissipation

end Helmholtz.Concentration.Shortening
end
