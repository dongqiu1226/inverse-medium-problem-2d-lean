import UniformEscape

/- Enlarge the observation disk without adding a trapping hypothesis.
Once an orbit has entered and left the earlier disk, it is a straight
ray for the rest of its positive lifetime. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Virial

variable {m : Plane → ℝ} {C R R' : ℝ} {X P : ℝ → Plane}

theorem after_exit (hl : leaves m R) (hm : Coefficient m C) (hf : flatOutside m R)
    (h : solves m X P) (he : energy m X P 0 = 1) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ t, a ≤ t → R < ‖X t‖ := by
  by_cases hhit : ∃ s : ℝ, 0 ≤ s ∧ ‖X s‖ ≤ R
  · obtain ⟨s,hs,hx⟩ := hhit
    have hE := (energy_conserved hm.diff hm.pos h 0 s).trans he
    have ht : energy m (fun t => X (t+s)) (fun t => P (t+s)) 0 = 1 := by
      simpa only [energy,zero_add] using hE
    obtain ⟨u,hu,ho⟩ := hl _ _ (h.translate s) ht (by simpa using hx)
    refine ⟨u+s,add_nonneg hu hs,?_⟩
    intro t ht'
    by_contra! hbad
    exact (not_lt_of_ge (ball_segment hm hf h he hx hbad _ ⟨by linarith,ht'⟩)) ho
  refine ⟨0,le_rfl,?_⟩
  intro t ht
  exact lt_of_not_ge fun hbad => hhit ⟨t,ht,hbad⟩

theorem free_future (hf : flatOutside m R) (h : solves m X P)
    {a : ℝ} (ha : ∀ t, a ≤ t → R < ‖X t‖) {t : ℝ} (ht : a ≤ t) :
    P t = P a ∧ X t = X a + (2*(t-a)) • P a := by
  have constant (g : ℝ → Plane) (hd : ∀ u, a ≤ u → HasDerivAt g 0 u)
      (s : ℝ) (hs : a ≤ s) : g s = g a := by
    have hc (u : ℝ) (hu : u ∈ Icc a s) : DifferentiableAt ℝ g u :=
      (hd u hu.1).differentiableAt
    have hb (u : ℝ) (hu : u ∈ Icc a s) : ‖deriv g u‖ ≤ 0 := by
      rw [(hd u hu.1).deriv,norm_zero]
    have hw := (convex_Icc a s).norm_image_sub_le_of_norm_deriv_le
      hc hb (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs)
    simpa [sub_eq_zero] using hw
  have hp := constant P (fun s hs => (exterior_derivative hf h (ha s hs)).2)
  let g := fun u : ℝ => X u-(2*(u-a)) • P a
  have hg (u : ℝ) (hu : a ≤ u) : HasDerivAt g 0 u := by
    have hx := (exterior_derivative hf h (ha u hu)).1
    rw [hp u hu] at hx
    have h₁ : HasDerivAt (fun y : ℝ => (2*(y-a)) • P a) ((2:ℝ) • P a) u := by
      simpa using ((((hasDerivAt_id' u).sub_const a).const_mul 2).smul_const (P a))
    have hd := hx.sub h₁
    rw [sub_self] at hd
    exact hd
  have h₂ := constant g hg t ht
  simp only [g,sub_self,mul_zero,zero_smul,sub_zero] at h₂
  exact ⟨hp t ht,sub_eq_iff_eq_add.mp h₂⟩

theorem leaves.enlarge (hl : leaves m R) (hm : Coefficient m C)
    (hf : flatOutside m R) (hRR : R ≤ R') : leaves m R' := by
  intro X P h he hx
  obtain ⟨a,ha,hout⟩ := after_exit hl hm hf h he
  have hr := (norm_nonneg (X 0)).trans hx
  have ht : 0 ≤ R'+1 := by linarith
  have hv : ‖P a‖^2 = 1 :=
    (momentum_square hm.diff hm.pos h he a).trans (hf _ (hout a le_rfl))
  have hp : ‖P a‖ = 1 := by nlinarith [norm_nonneg (P a)]
  let t := a+(R'+1)
  have ht' : a ≤ t := le_add_of_nonneg_right ht
  by_cases hit : R' < ‖X a‖
  · exact ⟨a,ha,hit⟩
  refine ⟨t,ha.trans ht',?_⟩
  have hs : X t-X a = (2*(t-a)) • P a := by
    rw [(free_future hf h hout ht').2,add_sub_cancel_left]
  have hq := norm_sub_le (X t) (X a)
  rw [hs,norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by norm_num)
    (sub_nonneg.mpr ht')),hp,mul_one] at hq
  unfold t at hq ⊢
  linarith

#print axioms after_exit
#print axioms free_future
#print axioms leaves.enlarge
end Helmholtz.Concentration.Virial
end
