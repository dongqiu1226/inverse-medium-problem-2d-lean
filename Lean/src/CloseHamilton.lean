import TrajectoryControl

/- Uniform separation for the conformal Hamiltonian on the unit energy
surface. The pointwise bounds are derived from quantitative C¹,¹ data,
without assuming injectivity of the endpoint map. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Virial
open Lines Lines.Endpoint BTwo

theorem inv_diff_small {a b d : ℝ}
    (ha : 1/2 ≤ a) (hb : 1/2 ≤ b) (hd : 0 ≤ d)
    (h : |a-b| ≤ d/2000) : |1/a-1/b| ≤ d/500 := by
  have h₁ : 0 < a := by linarith
  have h₂ : 0 < b := by linarith
  have he : 1/a-1/b = (b-a)/(a*b) := by field_simp <;> ring
  rw [he,abs_div,abs_sub_comm,abs_of_pos (mul_pos h₁ h₂),div_le_iff₀ (by positivity)]
  have hl : 1/4 ≤ a*b := by nlinarith
  linarith [mul_le_mul_of_nonneg_left hl hd]

theorem velocity_error {a b d : ℝ} {p q : Plane}
    (ha : 1/2 ≤ a) (hb : 1/2 ≤ b) (hd : 0 ≤ d) (hq : ‖q‖ ≤ 2)
    (hf : |a-b| ≤ d/2000) (hg : |a-1| ≤ 1/2000) :
    ‖(2/a) • p - (2/b) • q - (2:ℝ) • (p-q)‖ ≤ (d + ‖p-q‖)/100 := by
  have h₁ : 0 < a := by linarith
  have h₂ : 0 < b := by linarith
  have hx : |2/a-2| ≤ 1/500 := by
    rw [show 2/a-2 = 2*(1-a)/a by field_simp <;> ring,
      abs_div,abs_mul,abs_of_pos h₁,abs_sub_comm (1:ℝ),div_le_iff₀ h₁]
    norm_num
    linarith
  have hy : |2/a-2/b| ≤ d/250 := by
    rw [show 2/a-2/b = 2*(1/a-1/b) by ring,abs_mul]
    rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [inv_diff_small ha hb hd hf]
  have he : (2/a) • p - (2/b) • q - (2:ℝ) • (p-q) =
      (2/a-2) • (p-q) + (2/a-2/b) • q := by
    simp only [sub_smul,smul_sub]
    abel
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  have h₃ := mul_le_mul hy hq (norm_nonneg _) (by positivity)
  linarith [mul_le_mul_of_nonneg_right hx (norm_nonneg (p-q)),norm_nonneg (p-q)]

theorem force_error {a b d : ℝ} {f g : Plane →L[ℝ] ℝ} {v w : Plane}
    (ha : 1/2 ≤ a) (hb : 1/2 ≤ b) (hd : 0 ≤ d) (hf : |a-b| ≤ d/2000)
    (hg : ‖g‖ ≤ 1) (hc : ‖f-g‖ ≤ d/2000)
    (hv : ∀ u, inner ℝ u v = (1/a) * f u)
    (hw : ∀ u, inner ℝ u w = (1/b) * g u) :
    ‖v-w‖ ≤ d/100 := by
  let u := v-w
  have h₁ : 0 < a := by linarith
  have h₂ : |1/a| ≤ 2 := by rw [abs_of_pos (by positivity),div_le_iff₀ h₁]; linarith
  have h₃ := inv_diff_small ha hb hd hf
  have e : ‖u‖^2 = 1/a * ((f-g) u) + (1/a-1/b)*g u := by
    rw [← real_inner_self_eq_norm_sq]
    calc
      _ = inner ℝ u v - inner ℝ u w := inner_sub_right _ _ _
      _ = _ := by rw [hv,hw,ContinuousLinearMap.sub_apply]; ring
  have hfg : |(f-g) u| ≤ d/2000 * ‖u‖ := by
    rw [← Real.norm_eq_abs]
    exact ((f-g).le_opNorm u).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  have hgu : |g u| ≤ ‖u‖ := by
    rw [← Real.norm_eq_abs]
    exact (g.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg _) hg)
  have hu : ‖u‖^2 ≤ d/100 * ‖u‖ := by
    rw [e]
    apply (le_abs_self _).trans
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    have h₄ := mul_le_mul h₂ hfg (abs_nonneg _) (by norm_num)
    have h₅ := mul_le_mul h₃ hgu (abs_nonneg _) (by positivity)
    linarith [mul_nonneg hd (norm_nonneg u)]
  change ‖u‖ ≤ d/100
  by_cases h : ‖u‖ = 0
  · rw [h]; positivity
  rw [sq] at hu
  exact le_of_mul_le_mul_right hu (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))

theorem small_speed {m : Plane → ℝ} {X P : ℝ → Plane}
    (hm : Differentiable ℝ m) (hp : ∀ z, 1/2 ≤ m z ∧ m z ≤ 2)
    (h : solves m X P) (h₀ : energy m X P 0 = 1) (t : ℝ) :
    ‖P t‖ ≤ 2 ∧ ∃ v : Plane, HasDerivAt P v t ∧
      ∀ u, inner ℝ u v = (1/m (X t)) * fderiv ℝ m (X t) u := by
  have ha (z : Plane) : 0 < m z := lt_of_lt_of_le (by norm_num) (hp z).1
  have he := momentum_square hm ha h h₀ t
  obtain ⟨v,hv,hw⟩ := (h t).2
  have hn := (ha (X t)).ne'
  have hc : ‖P t‖^2 / m (X t)^2 = 1/m (X t) := by rw [he]; field_simp
  simp_rw [hc] at hw
  exact ⟨by nlinarith [(hp (X t)).2],v,hv,hw⟩

theorem close_hamilton {m : Plane → ℝ}
    (hm : Differentiable ℝ m) (hm₀ : ∀ z, |m z-1| ≤ 1/2000)
    (hm₁ : ∀ z, ‖fderiv ℝ m z‖ ≤ 1)
    (hf : ∀ x y, |m x-m y| ≤ ‖x-y‖/2000)
    (hd : ∀ x y, ‖fderiv ℝ m x - fderiv ℝ m y‖ ≤ ‖x-y‖/2000)
    {X Y P Q : ℝ → Plane} (h : solves m X P) (k : solves m Y Q)
    (he : energy m X P 0 = 1) (he' : energy m Y Q 0 = 1) (h₀ : X 0 = Y 0)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 2) :
    t*‖P 0-Q 0‖ ≤ ‖X t-Y t‖ ∧ ‖X t-Y t‖ ≤ 3*t*‖P 0-Q 0‖ ∧
      ‖(P t-Q t)-(P 0-Q 0)‖ ≤ t*‖P 0-Q 0‖/10 ∧
    ‖X t-Y t-(2*t) • (P 0-Q 0)‖ ≤ 3/10*(t*‖P 0-Q 0‖) := by
  have hp (z : Plane) : 1/2 ≤ m z ∧ m z ≤ 2 := by
    obtain ⟨hl,hu⟩ := abs_le.mp (hm₀ z)
    constructor <;> linarith
  refine short_separation (Z := fun s => X s-Y s) (W := fun s => P s-Q s)
    (by norm_num : (0:ℝ) ≤ 2) le_rfl (sub_eq_zero.mpr h₀) ?_ t ht
  intro u _
  obtain ⟨_,v,hv,hv'⟩ := small_speed hm hp h he u
  obtain ⟨hQ,w,hw,hw'⟩ := small_speed hm hp k he' u
  have hx := (hp (X u)).1
  have hy := (hp (Y u)).1
  refine ⟨_,_,(h u).1.sub (k u).1,hv.sub hw,?_,?_⟩
  · exact velocity_error hx hy (norm_nonneg _) hQ (hf _ _) (hm₀ _)
  · have hk := force_error hx hy (norm_nonneg _) (hf _ _) (hm₁ _) (hd _ _) hv' hw'
    exact hk.trans (by linarith [norm_nonneg (P u-Q u)])

/-- No nonzero launch variation at fixed travel time can have vanishing
endpoint variation. The differentiation hypothesis only asks for one
given family. Existence and regularity of the family are separate. -/
theorem no_fixed_time_collapse {m : Plane → ℝ}
    (hm : Differentiable ℝ m) (hm₀ : ∀ z, |m z-1| ≤ 1/2000)
    (hm₁ : ∀ z, ‖fderiv ℝ m z‖ ≤ 1)
    (hf : ∀ x y, |m x-m y| ≤ ‖x-y‖/2000)
    (hd : ∀ x y, ‖fderiv ℝ m x - fderiv ℝ m y‖ ≤ ‖x-y‖/2000)
    {X P : ℝ → ℝ → Plane} (h : ∀ a, solves m (X a) (P a))
    (he : ∀ a, energy m (X a) (P a) 0 = 1) (hc : ∀ a, X a 0 = X 0 0)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 2) {v w : Plane}
    (hv : HasDerivAt (fun a => P a 0) v 0) (hw : HasDerivAt (fun a => X a t) w 0) :
    t*‖v‖ ≤ ‖w‖ := by
  have hlt : t ∈ Icc (0:ℝ) 2 := ⟨ht.1.le,ht.2⟩
  have h₁ := (hasDerivAt_iff_tendsto_slope.mp hv).norm
  have h₂ := (hasDerivAt_iff_tendsto_slope.mp hw).norm
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds.mul h₁) h₂
  filter_upwards with a
  have hbound := (close_hamilton hm hm₀ hm₁ hf hd (h a) (h 0) (he a) (he 0) (hc a) t hlt).1
  simp only [slope_def_module,sub_zero,norm_smul]
  rw [mul_left_comm t]
  exact mul_le_mul_of_nonneg_left hbound (norm_nonneg _)

#print axioms inv_diff_small
#print axioms velocity_error
#print axioms force_error
#print axioms small_speed
#print axioms close_hamilton
#print axioms no_fixed_time_collapse
end Helmholtz.Concentration.Virial
end
