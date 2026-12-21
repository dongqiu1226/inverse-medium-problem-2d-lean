import PotentialRadius

/-!
Lemma 2.1 and Appendix A, lines 2803–2817 and 2829–2830. Quantitative jet estimates use no bound on the second derivative of either metric and do not require close metrics off the disk.
-/
noncomputable section
open Set Filter
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Coarse

structure Bounds (m : Fn) (C : ℝ) : Prop where
  one : 1 ≤ C
  pos : ∀ x, 0 < m x
  upper : ∀ x, m x ≤ C
  inv : ∀ x, 1/m x ≤ C
  grad : ∀ x, ‖fderiv ℝ m x‖ ≤ C

def Jet (m n : Fn) (ε : ℝ) (x : Plane) :=
  |m x - n x| ≤ ε ∧ ‖fderiv ℝ m x - fderiv ℝ n x‖ ≤ ε

variable {m n f : Fn} {C d ε G : ℝ}

theorem Bounds.cp (h : Bounds m C) : 0 < C := zero_lt_one.trans_le h.one

theorem of_coefficient (hm : Coefficient m C) : Bounds m C :=
  ⟨hm.one,hm.pos,hm.upper,hm.inv,hm.grad⟩

theorem Bounds.force_bound (hm : Bounds m C) (x : Plane) : ‖force m x‖ ≤ C^2 := by
  have hf := force_inner m x (force m x)
  rw [real_inner_self_eq_norm_sq] at hf
  have he := (fderiv ℝ m x).le_opNorm (force m x)
  rw [Real.norm_eq_abs] at he
  have hv := (le_abs_self _).trans
    (he.trans (mul_le_mul_of_nonneg_right (hm.grad x) (norm_nonneg _)))
  have hp := hm.pos x
  have hc := hm.cp
  have hl : ‖force m x‖^2 ≤ C*(C*‖force m x‖) := by
    rw [hf]
    exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans
      (mul_le_mul_of_nonneg_right (hm.inv x) (by positivity))
  rcases (norm_nonneg (force m x)).eq_or_lt with h | h
  · rw [← h]
    exact sq_nonneg _
  · exact le_of_mul_le_mul_right (by nlinarith only [hl]) h

theorem jet_identity {x : Plane} (hp : 0 < m x) (hq : 0 < n x) (y : Plane) :
    inner ℝ y (force m x - force n x) =
      (1/m x)*((fderiv ℝ m x-fderiv ℝ n x) y +
        (n x-m x)*inner ℝ y (force n x)) := by
  rw [inner_sub_right,force_inner,force_inner,ContinuousLinearMap.sub_apply]
  field_simp
  <;> ring

theorem jet_force (hn : Bounds n C) {x : Plane} (hp : 0 < m x) (hi : 1/m x ≤ 2*C)
    (hε : 0 ≤ ε) (hc : Jet m n ε x) :
    ‖force m x-force n x‖ ≤ (2*forceCost C)*ε := by
  let v := force m x-force n x
  have hC := hn.cp
  have ha : |(fderiv ℝ m x-fderiv ℝ n x) v| ≤ ε*‖v‖ := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ m x-fderiv ℝ n x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hc.2 (norm_nonneg _))
  have hb : |(n x-m x)*inner ℝ v (force n x)| ≤ ε*(‖v‖*C^2) := by
    rw [abs_mul,abs_sub_comm]
    exact mul_le_mul hc.1
      ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hn.force_bound x) (norm_nonneg _))) (abs_nonneg _) hε
  have hi : ‖v‖^2 ≤ (2*forceCost C)*ε*‖v‖ := by
    have hw : inner ℝ v v = _ := jet_identity hp (hn.pos x) v
    rw [← real_inner_self_eq_norm_sq,hw]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_of_pos (div_pos zero_lt_one hp)]
    refine (mul_le_mul hi ((abs_add_le _ _).trans (add_le_add ha hb))
      (abs_nonneg _) (by positivity)).trans_eq ?_
    unfold forceCost
    ring
  change ‖v‖ ≤ _
  rcases (norm_nonneg v).eq_or_lt with hv | hv
  · rw [← hv]
    unfold forceCost
    positivity
  · exact le_of_mul_le_mul_right (by simpa only [sq] using hi) hv

theorem hessian_shift {x : Plane} {D : ℝ} (hv : ‖force m x-force n x‖ ≤ D)
    (hg : ‖fderiv ℝ f x‖ ≤ G) (y : Plane) :
    metricHessian m f x y - metricHessian n f x y ≤
      3/2*G*D*‖y‖^2 := by
  have hG := (norm_nonneg _).trans hg
  have hd (v : Plane) : |fderiv ℝ f x v| ≤ G*‖v‖ := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ f x).le_opNorm v).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
  have h₁ : (‖y‖^2/2)*fderiv ℝ f x (force m x-force n x) ≤
      (‖y‖^2/2)*(G*D) :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      ((hd _).trans (mul_le_mul_of_nonneg_left hv hG))) (by positivity)
  have h₂ : -(inner ℝ y (force m x-force n x)*fderiv ℝ f x y) ≤
      (‖y‖*D)*(G*‖y‖) := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hv (norm_nonneg _))) (hd y) (abs_nonneg _)
      (mul_nonneg (norm_nonneg y) ((norm_nonneg _).trans hv))
  rw [hessian_difference,sub_eq_add_neg]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem Bounds.neighbour (hm : Bounds m C) {x : Plane} (he : ε ≤ 1/(2*C))
    (h : Jet n m ε x) : 0 < n x ∧ 1/n x ≤ 2*C ∧ n x ≤ 2*C := by
  have hC := hm.cp
  have hi := hm.inv x
  have hp : 0 < 2*C := by positivity
  have h₁ : 1/C ≤ m x := (div_le_iff₀ hC).mpr
    (by simpa only [mul_comm] using (div_le_iff₀ (hm.pos x)).mp hi)
  have h₂ : 1/(2*C) ≤ n x := by
    have ht := (abs_le.mp h.1).1
    have he' : 1/C = 2*(1/(2*C)) := by field_simp
    linarith
  have h₃ := (one_div_pos.mpr hp).trans_le h₂
  refine ⟨h₃,(div_le_iff₀ h₃).mpr ?_,?_⟩
  · simpa only [mul_comm] using (div_le_iff₀ hp).mp h₂
  · have h₄ : 1/(2*C) ≤ 1 := (div_le_iff₀ hp).mpr (by linarith [hm.one])
    linarith [(abs_le.mp h.1).2,hm.upper x,hm.one]

#print axioms Bounds.cp
#print axioms of_coefficient
#print axioms Bounds.force_bound
#print axioms jet_identity
#print axioms jet_force
#print axioms hessian_shift
#print axioms Bounds.neighbour

end Helmholtz.Concentration.Shortening.Rounding.Coarse
end
