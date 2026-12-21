import MomentumClip

/- The common bound C covers m, 1/m, the first derivative and the
Lipschitz seminorm of that derivative. No flow estimates are inputs. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Virial

structure Coefficient (m : Plane → ℝ) (C : ℝ) : Prop where
  one : 1 ≤ C
  diff : Differentiable ℝ m
  pos : ∀ x, 0 < m x
  upper : ∀ x, m x ≤ C
  inv : ∀ x, 1/m x ≤ C
  grad : ∀ x, ‖fderiv ℝ m x‖ ≤ C
  lip : ∀ x y, ‖fderiv ℝ m x - fderiv ℝ m y‖ ≤ C*‖x-y‖

variable {m : Plane → ℝ} {C : ℝ}

theorem Coefficient.cp (h : Coefficient m C) : 0 < C := zero_lt_one.trans_le h.one

theorem Coefficient.space (h : Coefficient m C) (x y : Plane) :
    |m x - m y| ≤ C*‖x-y‖ := by
  rw [← Real.norm_eq_abs]
  exact (convex_univ : Convex ℝ (univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => h.diff z) (fun z _ => h.grad z) (mem_univ y) (mem_univ x)

theorem reciprocal_change {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ha' : 1/a ≤ C) (hb' : 1/b ≤ C) : |1/a-1/b| ≤ C^2*|a-b| := by
  have hp : 0 < C := lt_of_lt_of_le (by positivity) ha'
  rw [show 1/a-1/b = (1/a)*(1/b)*(b-a) by field_simp <;> ring,
    abs_mul,abs_of_pos (by positivity),abs_sub_comm b a,sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul ha' hb' (by positivity) hp.le) (abs_nonneg _)

theorem Coefficient.invdist (h : Coefficient m C) (x y : Plane) :
    |1/m x - 1/m y| ≤ C^3*‖x-y‖ := by
  apply (reciprocal_change (h.pos x) (h.pos y) (h.inv x) (h.inv y)).trans
  exact (mul_le_mul_of_nonneg_left (h.space x y) (sq_nonneg _)).trans_eq (by ring)

theorem scaled_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (x y : E) :
    ‖a • x - b • y‖ ≤ |a| *‖x-y‖ + |a-b| *‖y‖ := by
  have h : a • x - b • y = a • (x-y) + (a-b) • y := by
    rw [smul_sub,sub_smul]
    abel
  rw [h]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]

theorem Coefficient.speed_lip (h : Coefficient m C) (x y p q : Plane) :
    ‖speed m (C+1) x p - speed m (C+1) y q‖ ≤
      4*C*‖p-q‖ + 2*C^3*(C+1)*‖x-y‖ := by
  have hp := h.cp
  have hx := h.pos x
  have h₀ : |2/m x| ≤ 2*C := by
    rw [abs_of_pos (by positivity)]
    rw [show 2/m x = 2*(1/m x) by ring]
    exact mul_le_mul_of_nonneg_left (h.inv x) (by norm_num)
  have h₁ : |2/m x-2/m y| ≤ 2*(C^3*‖x-y‖) := by
    rw [show 2/m x-2/m y = 2*(1/m x-1/m y) by ring,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (h.invdist x y) (by norm_num)
  have hr : 0 < C+1 := by positivity
  unfold speed
  apply (scaled_pair _ _ _ _).trans
  apply (add_le_add (mul_le_mul h₀ (clip_lip hr p q) (norm_nonneg _) (by positivity))
    (mul_le_mul h₁ (clip_norm hr q) (norm_nonneg _) (by positivity))).trans
  exact le_of_eq (by ring)

theorem Coefficient.force_lip (h : Coefficient m C) (x y : Plane) :
    ‖force m x - force m y‖ ≤ (C^2+C^4)*‖x-y‖ := by
  have hp := h.cp
  have hx := h.pos x
  have h₀ : |1/m x| ≤ C := by rw [abs_of_pos (by positivity)]; exact h.inv x
  rw [force,force,riesz_dist]
  apply (scaled_pair _ _ _ _).trans
  apply (add_le_add (mul_le_mul h₀ (h.lip x y) (norm_nonneg _) hp.le)
    (mul_le_mul (h.invdist x y) (h.grad y) (norm_nonneg _) (by positivity))).trans
  exact le_of_eq (by ring)

def rate (C : ℝ) := 2*(1 + 4*C + 2*C^3*(C+1) + C^2 + C^4)

theorem rate_lower (hC : 0 ≤ C) : 1 ≤ rate C := by
  unfold rate
  linarith [show 0 ≤ C^3*(C+1) by positivity, sq_nonneg C, show 0 ≤ C^4 by positivity]

theorem Coefficient.field_lip (h : Coefficient m C) (z w : Plane × Plane) :
    ‖field m (C+1) z - field m (C+1) w‖ ≤ rate C/2 * ‖z-w‖ := by
  have hp := h.cp
  have hz : ‖z.1-w.1‖ ≤ ‖z-w‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have hw : ‖z.2-w.2‖ ≤ ‖z-w‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  rw [Prod.norm_def]
  apply max_le
  · apply (h.speed_lip _ _ _ _).trans
    apply (add_le_add (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 4*C))
      (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 2*C^3*(C+1)))).trans
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold rate
    linarith [sq_nonneg C,show 0 ≤ C^4 by positivity]
  · apply (h.force_lip _ _).trans
    apply (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ C^2+C^4)).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold rate
    linarith [show 0 ≤ C^3*(C+1) by positivity]

theorem Coefficient.field_cont (h : Coefficient m C) :
    Continuous (field m (C+1)) := by
  have hr := rate_lower h.cp.le
  have hl : LipschitzWith ⟨rate C/2,by linarith⟩ (field m (C+1)) := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    rw [dist_eq_norm,dist_eq_norm]
    exact h.field_lip z w
  exact hl.continuous

#print axioms Coefficient.cp
#print axioms Coefficient.space
#print axioms reciprocal_change
#print axioms Coefficient.invdist
#print axioms scaled_pair
#print axioms Coefficient.speed_lip
#print axioms Coefficient.force_lip
#print axioms rate_lower
#print axioms Coefficient.field_lip
#print axioms Coefficient.field_cont
end Helmholtz.Concentration.Virial
end
