import ProfileSeparation

/- Endpoint uniqueness for paths with possibly different times. A
fixed-time estimate on its own does not give this conclusion. The two
initial momenta have equal norm because they start at the same point
and have the same energy. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Virial
open Lines Lines.Endpoint BTwo

theorem separated_initial {p q : Plane} {t s : ℝ}
    (hn : ‖p‖ = ‖q‖) (hp : 1/2 ≤ ‖q‖) (ht : 0 ≤ t) (hs : t ≤ s) :
    s-t ≤ 2*‖t • p - s • q‖ ∧ t*‖p-q‖ ≤ 2*‖t • p - s • q‖ := by
  have huv := norm_sub_norm_le (s • q) (t • p)
  rw [norm_sub_rev,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (ht.trans hs),abs_of_nonneg ht,hn] at huv
  have hb : (s-t)*‖q‖ ≤ ‖t • p - s • q‖ := by linarith
  have hl := mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hs)
  refine ⟨by linarith,?_⟩
  have he : t • (p-q) = (t • p - s • q) + (s-t) • q := by
    rw [smul_sub,sub_smul]
    abel
  have h := norm_add_le (t • p - s • q) ((s-t) • q)
  rw [← he,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg ht,abs_of_nonneg (sub_nonneg.mpr hs)] at h
  linarith

theorem path_velocity_close {m : Plane → ℝ}
    (hm : Differentiable ℝ m) (h₀ : ∀ z, |m z-1| ≤ 1/2000)
    (h₁ : ∀ z, ‖fderiv ℝ m z‖ ≤ 1/2000)
    {X P : ℝ → Plane} (h : solves m X P) (he : energy m X P 0 = 1)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 2) :
    ‖(2/m (X t)) • P t - (2:ℝ) • P 0‖ ≤ 1/10 := by
  have hp (z : Plane) : 1/2 ≤ m z ∧ m z ≤ 2 := by
    obtain ⟨hl,hu⟩ := abs_le.mp (h₀ z)
    constructor <;> linarith
  have hs (s : ℝ) (_hs : s ∈ Icc (0:ℝ) 2) :
      ∃ v : Plane, HasDerivAt P v s ∧ ‖v‖ ≤ 1/100 := by
    obtain ⟨_,v,hv,hv'⟩ := small_speed hm hp h he s
    have hz : ∀ u : Plane, inner ℝ u (0:Plane) =
        (1/m (X s)) * (0 : Plane →L[ℝ] ℝ) u := by simp
    have hF : ‖fderiv ℝ m (X s) - (0 : Plane →L[ℝ] ℝ)‖ ≤ 1/2000 := by
      simpa using h₁ (X s)
    have hb := force_error (hp (X s)).1 (hp (X s)).1 (by norm_num : (0:ℝ) ≤ 1)
      (by norm_num) (by simp : ‖(0 : Plane →L[ℝ] ℝ)‖ ≤ 1) hF hv' hz
    exact ⟨v,hv,by simpa only [sub_zero] using hb⟩
  have hb := increment_bound (by norm_num) hs ht
  have hP := (small_speed hm hp h he t).1
  have hv := velocity_error (hp (X t)).1 (by norm_num : (1:ℝ)/2 ≤ 1)
    (by norm_num : (0:ℝ) ≤ 1) (p := P t) (q := 0) (by simp) (h₀ _) (h₀ _)
  simp only [smul_zero,sub_zero] at hv
  have ht' : (2/m (X t)) • P t - (2:ℝ) • P 0 =
      ((2/m (X t)) • P t - (2:ℝ) • P t) + (2:ℝ) • (P t-P 0) := by
    rw [smul_sub]
    abel
  rw [ht']
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [ht.2]

theorem one_path_remainder {m : Plane → ℝ}
    (hm : Differentiable ℝ m) (h₀ : ∀ z, |m z-1| ≤ 1/2000)
    (h₁ : ∀ z, ‖fderiv ℝ m z‖ ≤ 1/2000)
    {X P : ℝ → Plane} (h : solves m X P) (he : energy m X P 0 = 1)
    {t s : ℝ} (ht : 0 ≤ t) (hs : t ≤ s) (hT : s ≤ 2) :
    ‖X s - X t - (2*(s-t)) • P 0‖ ≤ (s-t)/10 := by
  let g := fun u : ℝ => X (u+t) - (2*u) • P 0
  have hd (u : ℝ) (hu : u ∈ Icc 0 (s-t)) :
      ∃ v : Plane, HasDerivAt g v u ∧ ‖v‖ ≤ 1/10 := by
    have hl : HasDerivAt (fun y : ℝ => (2*y) • P 0) ((2:ℝ) • P 0) u := by
      simpa only [mul_one] using (((hasDerivAt_id' u).const_mul 2).smul_const (P 0))
    have hv : HasDerivAt (fun y => X (y+t)) ((2/m (X (u+t))) • P (u+t)) u :=
      (by simpa [Function.comp_def] using
        ((h (u+t)).1.scomp u ((hasDerivAt_id' u).add_const t)))
    exact ⟨_,hv.sub hl,path_velocity_close hm h₀ h₁ h he
      ⟨add_nonneg hu.1 ht,by linarith [hu.2]⟩⟩
  have hb := increment_bound (by norm_num) hd
    (show s-t ∈ Icc 0 (s-t) from ⟨sub_nonneg.mpr hs,le_rfl⟩)
  simp only [g,sub_add_cancel,zero_add,mul_zero,zero_smul,sub_zero] at hb
  rw [sub_right_comm]
  exact hb.trans_eq (by ring)


theorem flight_estimate {m : Plane → ℝ}
    (hm : Differentiable ℝ m) (h₀ : ∀ z, |m z-1| ≤ 1/2000)
    (h₁ : ∀ z, ‖fderiv ℝ m z‖ ≤ 1/2000)
    (hf : ∀ x y, |m x-m y| ≤ ‖x-y‖/2000)
    (hd : ∀ x y, ‖fderiv ℝ m x - fderiv ℝ m y‖ ≤ ‖x-y‖/2000)
    {X P Y Q : ℝ → Plane} (h : solves m X P) (k : solves m Y Q)
    (he : energy m X P 0 = 1) (hk : energy m Y Q 0 = 1) (hx : X 0 = Y 0)
    {t s : ℝ} (ht : 0 ≤ t) (hs : t ≤ s) (hT : s ≤ 2) :
    ‖t • P 0 - s • Q 0‖ ≤ ‖X t-Y s‖ ∧
    s-t ≤ 2*‖X t-Y s‖ ∧ t*‖P 0-Q 0‖ ≤ 2*‖X t-Y s‖ ∧
    ‖X t-Y s-(2:ℝ) • (t • P 0 - s • Q 0)‖ ≤ ‖t • P 0 - s • Q 0‖ := by
  have hp (z : Plane) : 0 < m z := by linarith [(abs_le.mp (h₀ z)).1]
  have hp₀ := momentum_square hm hp h he 0
  have hq₀ := momentum_square hm hp k hk 0
  rw [hx] at hp₀
  have hu : ‖P 0‖ = ‖Q 0‖ := by
    nlinarith [norm_nonneg (P 0),norm_nonneg (Q 0)]
  have hl : 1/2 ≤ ‖Q 0‖ := by nlinarith [(abs_le.mp (h₀ (Y 0))).1,norm_nonneg (Q 0)]
  have h₁' (z : Plane) : ‖fderiv ℝ m z‖ ≤ 1 := (h₁ z).trans (by norm_num)
  obtain ⟨hd',ht'⟩ := separated_initial hu hl ht hs
  have hsep := (close_hamilton hm h₀ h₁' hf hd h k he hk hx t ⟨ht,hs.trans hT⟩).2.2.2
  have hinc := one_path_remainder hm h₀ h₁ k hk ht hs hT
  have hsplit : X t-Y s-(2:ℝ) • (t • P 0 - s • Q 0) =
      X t-Y t-(2*t) • (P 0-Q 0) - (Y s-Y t-(2*(s-t)) • Q 0) := by
    simp only [mul_smul,smul_sub,sub_smul]
    abel
  have he₁ : ‖X t-Y s-(2:ℝ) • (t • P 0 - s • Q 0)‖ ≤ ‖t • P 0 - s • Q 0‖ := by
    rw [hsplit]
    apply (norm_sub_le _ _).trans
    linarith [norm_nonneg (t • P 0 - s • Q 0)]
  have he₂ := norm_sub_norm_le ((2:ℝ) • (t • P 0 - s • Q 0)) (X t-Y s)
  rw [norm_sub_rev ((2:ℝ) • (t • P 0 - s • Q 0)) (X t-Y s),norm_smul,
    Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)] at he₂
  exact ⟨by linarith,by linarith,by linarith,he₁⟩

theorem ordered_same_hit {m : Plane → ℝ}
    (hm : Differentiable ℝ m) (h₀ : ∀ z, |m z-1| ≤ 1/2000)
    (h₁ : ∀ z, ‖fderiv ℝ m z‖ ≤ 1/2000)
    (hf : ∀ x y, |m x-m y| ≤ ‖x-y‖/2000)
    (hd : ∀ x y, ‖fderiv ℝ m x - fderiv ℝ m y‖ ≤ ‖x-y‖/2000)
    {X P Y Q : ℝ → Plane} (h : solves m X P) (k : solves m Y Q)
    (he : energy m X P 0 = 1) (hk : energy m Y Q 0 = 1) (hx : X 0 = Y 0)
    {t s : ℝ} (ht : 0 < t) (hs : t ≤ s) (hT : s ≤ 2) (hy : X t = Y s) :
    t = s ∧ P 0 = Q 0 := by
  obtain ⟨_,h₂,h₃,_⟩ := flight_estimate hm h₀ h₁ hf hd h k he hk hx ht.le hs hT
  rw [hy,sub_self,norm_zero] at h₂ h₃
  refine ⟨by linarith,sub_eq_zero.mp (norm_eq_zero.mp ?_)⟩
  exact le_antisymm (le_of_mul_le_mul_left (by simpa using h₃ : t*‖P 0-Q 0‖ ≤ t*0) ht)
    (norm_nonneg _)

/-- The common hit can occur at an arbitrary positive time. The virial
estimate restricts both times to the interval of the comparison theorem.
No surjectivity of a shooting map is asserted here. -/
theorem same_hit {m : Plane → ℝ}
    (hm : Differentiable ℝ m) (h₀ : ∀ z, |m z-1| ≤ 1/2000)
    (h₁ : ∀ z, ‖fderiv ℝ m z‖ ≤ 1/2000)
    (hf : ∀ x y, |m x-m y| ≤ ‖x-y‖/2000)
    (hd : ∀ x y, ‖fderiv ℝ m x - fderiv ℝ m y‖ ≤ ‖x-y‖/2000)
    (hb : ∀ z, ‖fderiv ℝ m z‖ * ‖z‖ ≤ m z)
    {X P Y Q : ℝ → Plane} (h : solves m X P) (k : solves m Y Q)
    (he : energy m X P 0 = 1) (hk : energy m Y Q 0 = 1) (hx : X 0 = Y 0)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (hy : X t = Y s)
    (hstart : ‖X 0‖ ≤ 1/2) (hfinish : ‖X t‖ ≤ 1/2) :
    t = s ∧ P 0 = Q 0 ∧
    ∀ r ∈ Icc (0:ℝ) 2, X r = Y r ∧ P r = Q r := by
  have hp (z : Plane) : 0 < m z := by linarith [(abs_le.mp (h₀ z)).1]
  have hu (z : Plane) : m z ≤ 2 := by linarith [(abs_le.mp (h₀ z)).2]
  have ha : t = s ∧ P 0 = Q 0 := by
    rcases le_total t s with hl|hl
    · have hs' : s ≤ 2 := by
        by_contra! hl'
        rw [hx] at hstart
        rw [hy] at hfinish
        exact (not_lt_of_ge hfinish) (no_return hm hp hu hb k hk hstart
          (by rw [sub_zero,abs_of_pos hs]; linarith))
      exact ordered_same_hit hm h₀ h₁ hf hd h k he hk hx ht hl hs' hy
    · have ht' : t ≤ 2 := by
        by_contra! hl'
        exact (not_lt_of_ge hfinish) (no_return hm hp hu hb h he hstart
          (by rw [sub_zero,abs_of_pos ht]; linarith))
      obtain ⟨ha,hp'⟩ := ordered_same_hit hm h₀ h₁ hf hd k h hk he hx.symm hs hl ht' hy.symm
      exact ⟨ha.symm,hp'.symm⟩
  refine ⟨ha.1,ha.2,?_⟩
  intro r hr
  have h₁' (z : Plane) : ‖fderiv ℝ m z‖ ≤ 1 := (h₁ z).trans (by norm_num)
  obtain ⟨_,hu',hv,_⟩ := close_hamilton hm h₀ h₁' hf hd h k he hk hx r hr
  simp only [ha.2,sub_self,sub_zero,norm_zero,mul_zero,zero_div] at hu' hv
  exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hu' (norm_nonneg _))),
    sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hv (norm_nonneg _)))⟩

#print axioms separated_initial
#print axioms path_velocity_close
#print axioms one_path_remainder
#print axioms flight_estimate
#print axioms ordered_same_hit
#print axioms same_hit
end Helmholtz.Concentration.Virial
end
