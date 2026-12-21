import Helmholtz.Interfaces
import Helmholtz.P1Path

/-! Lemmas 4.2 and 4.7, lines 845–891 and 1191–1197, C. Energy
conservation and boundedness of physical Hamiltonian trajectories for
a differentiable positive coefficient. -/
noncomputable section
open Set Helmholtz.Interfaces
namespace Helmholtz.P1S4Energy

variable {a : Data.Plane → ℝ} {z : Pair} {u : ℝ → Pair}

theorem components (h : Trajectory a z u) (t : ℝ) :
    HasDerivAt (fun s => (u s).1) ((2 / a (u t).1) • (u t).2) t ∧
    HasDerivAt (fun s => (u s).2)
      ((‖(u t).2‖^2 / (a (u t).1)^2) • gradient a (u t).1) t :=
  ⟨(ContinuousLinearMap.fst ℝ Data.Plane Data.Plane).hasFDerivAt.comp_hasDerivAt t (h.2 t),
    (ContinuousLinearMap.snd ℝ Data.Plane Data.Plane).hasFDerivAt.comp_hasDerivAt t (h.2 t)⟩

theorem conserve (ha : Differentiable ℝ a) (hp : ∀ x, 0 < a x)
    (h : Trajectory a z u) (t : ℝ) :
    ‖(u t).2‖^2 / a (u t).1 = ‖z.2‖^2 / a z.1 := by
  let e := fun s => ‖(u s).2‖^2 / a (u s).1
  have he (s : ℝ) : HasDerivAt e 0 s := by
    obtain ⟨hx,hv⟩ := components h s
    have hd := (ha (u s).1).hasFDerivAt.comp_hasDerivAt s hx
    have hne := (hp (u s).1).ne'
    have hc := hv.norm_sq.div hd hne
    have h0 (x v : Data.Plane) :
        (2 * inner ℝ v ((‖v‖^2 / (a x)^2) • gradient a x) * a x -
          ‖v‖^2 * fderiv ℝ a x ((2 / a x) • v)) / (a x)^2 = 0 := by
      rw [real_inner_smul_right,real_inner_comm (gradient a x) v,
        inner_gradient_left,map_smul,smul_eq_mul]
      have hax := (hp x).ne'
      field_simp
      ring
    simp only [Function.comp_apply,h0] at hc
    exact hc
  have hconst := is_const_of_deriv_eq_zero (f:=e) (fun s => (he s).differentiableAt)
    (fun s => (he s).deriv) t 0
  simpa only [e,h.1] using hconst

theorem momentum {c D R : ℝ} (ha : Differentiable ℝ a)
    (hc : 0 < c) (hl : ∀ x, c ≤ a x) (hh : ∀ x, a x ≤ D)
    (hz : ‖z.2‖ ≤ R) (h : Trajectory a z u) (t : ℝ) :
    ‖(u t).2‖ ≤ Real.sqrt (R^2/c*D) := by
  have hp (x) := hc.trans_le (hl x)
  have hd : 0 < D := (hp z.1).trans_le (hh _)
  have he := (div_eq_iff (hp _).ne').mp (conserve ha hp h t)
  apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
  rw [he]
  exact mul_le_mul (div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hz 2)
    hc (hl _)) (hh _) (hp _).le (by positivity)

theorem spatial {c D R : ℝ} (ha : Differentiable ℝ a)
    (hc : 0 < c) (hl : ∀ x, c ≤ a x) (hh : ∀ x, a x ≤ D)
    (hz : ‖z.2‖ ≤ R) (h : Trajectory a z u) (t : ℝ) :
    ‖(u t).1-z.1‖ ≤ 2/c * Real.sqrt (R^2/c*D) * |t| := by
  let F := fun s => (2 / a (u s).1) • (u s).2
  have hF (s : ℝ) : ‖F s‖ ≤ 2/c * Real.sqrt (R^2/c*D) := by
    have hp := hc.trans_le (hl (u s).1)
    unfold F
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hc (hl _))
      (momentum ha hc hl hh hz h s) (norm_nonneg _) (by positivity)
  have H := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f':=F) (fun s _ => (components h s).1.hasDerivWithinAt) (fun s _ => hF s)
    (mem_univ 0) (mem_univ t)
  simpa only [h.1,sub_zero,Real.norm_eq_abs] using H

theorem compact_control {c D R T : ℝ} (ha : Differentiable ℝ a)
    (hc : 0 < c) (hl : ∀ x, c ≤ a x) (hh : ∀ x, a x ≤ D)
    (hz : ‖z‖ ≤ R) (h : Trajectory a z u) {t : ℝ} (ht : |t| ≤ T) :
    let P := Real.sqrt (R^2/c*D)
    u t ∈ Metric.closedBall (0:Pair) (max (2/c * P * T + R) P) := by
  intro P
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
  have hz' := (norm_snd_le z).trans hz
  have h₁ := spatial ha hc hl hh hz' h t
  have h₂ := momentum ha hc hl hh hz' h t
  have ht' := h₁.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  exact ⟨((norm_le_norm_sub_add (u t).1 z.1).trans
    (add_le_add ht' ((norm_fst_le z).trans hz))).trans (le_max_left _ _),
    h₂.trans (le_max_right _ _)⟩

#print axioms components
#print axioms conserve
#print axioms momentum
#print axioms spatial
#print axioms compact_control
end Helmholtz.P1S4Energy
end
