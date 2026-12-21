import UniformTaylor
import RayDrift

/- The competitor reflects the ray about the straight chord. A Taylor
remainder and a symmetric difference suffice to expose cubic order.
The term in the velocity difference integrates to zero, and the term
in the chord coefficient is kept until the last step. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Virial
open Lines Lines.Endpoint BTwo

theorem symmetric_values {g : Plane → ℝ} {δ R : ℝ} (hδ : 0 ≤ δ)
    (hg : Differentiable ℝ g) (hl : ∀ x, |g x| ≤ δ)
    (hf : ∀ z w, |g z-g w| ≤ δ*‖z-w‖)
    (hD : ∀ z w, ‖fderiv ℝ g z-fderiv ℝ g w‖ ≤ δ*‖z-w‖)
    (z Y : Plane) (hY : ‖Y‖ ≤ R) :
    |g (z+Y)+g (z-Y)-2*g z| ≤ 2*δ*R^2 ∧
      |g (z+Y)-g (z-Y)| ≤ 2*δ*R ∧ |g (z+Y)+g (z-Y)| ≤ 2*δ := by
  have hp := quadraticTaylor hδ hg hD z (z+Y)
  have hm := quadraticTaylor hδ hg hD z (z-Y)
  have h₁ := hf (z+Y) z
  have h₂ := hf (z-Y) z
  simp only [add_sub_cancel_left,show z-Y-z = -Y by abel,map_neg,norm_neg] at hp hm h₁ h₂
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hY 2) hδ
  have h₄ := mul_le_mul_of_nonneg_left hY hδ
  refine ⟨?_,?_,?_⟩
  · rw [abs_le]
    constructor <;> linarith [(abs_le.mp hp).1,(abs_le.mp hp).2,(abs_le.mp hm).1,(abs_le.mp hm).2]
  · rw [abs_le]
    constructor <;> linarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,(abs_le.mp h₂).2]
  exact (abs_add_le _ _).trans ((add_le_add (hl _) (hl _)).trans_eq (two_mul δ).symm)

theorem mirror_residual {a b c δ R : ℝ} {D W : Plane}
    (hδ : 0 ≤ δ) (hD : ‖D‖ ≤ 1) (hW : ‖W‖ ≤ R)
    (hs : |a+b-2*c| ≤ 2*δ*R^2) (hd : |a-b| ≤ 2*δ*R) (hb : |a+b| ≤ 2*δ) :
    (1-b)*‖D-W‖^2 - (1+a)*‖D+W‖^2 + 4*inner ℝ D W + 2*c*‖D‖^2 ≤
      8*δ*R^2 := by
  have hr := (norm_nonneg _).trans hW
  have hw : |inner ℝ D W| ≤ R := by
    rw [← Real.norm_eq_abs]
    exact (norm_inner_le_norm _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hD).trans hW)
  have h₁ := mul_le_mul hs (pow_le_pow_left₀ (norm_nonneg _) hD 2) (sq_nonneg _) (by positivity)
  have h₂ := mul_le_mul hd hw (abs_nonneg _) (by positivity)
  have h₃ := mul_le_mul hb (pow_le_pow_left₀ (norm_nonneg _) hW 2) (sq_nonneg _) (by positivity)
  rw [← abs_of_nonneg (sq_nonneg ‖D‖),← abs_mul] at h₁
  rw [← abs_mul] at h₂
  rw [← abs_of_nonneg (sq_nonneg ‖W‖),← abs_mul] at h₃
  have hplus : ‖D+W‖^2 = ‖D‖^2 + 2*inner ℝ D W + ‖W‖^2 := by
    rw [← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,inner_add_right,
      real_inner_comm W D,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    ring
  have hminus : ‖D-W‖^2 = ‖D‖^2 - 2*inner ℝ D W + ‖W‖^2 := by
    rw [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,
      real_inner_comm W D,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    ring
  rw [hplus,hminus]
  linarith [(abs_le.mp h₁).1,(abs_le.mp h₂).1,(abs_le.mp h₃).1]

theorem reflected_bound {g : Plane → ℝ} {δ T ε : ℝ} (hδ : 0 ≤ δ)
    (hg : Differentiable ℝ g) (hl : ∀ x, |g x| ≤ δ)
    (hf : ∀ z w, |g z-g w| ≤ δ*‖z-w‖)
    (hD : ∀ z w, ‖fderiv ℝ g z-fderiv ℝ g w‖ ≤ δ*‖z-w‖)
    {z Y D W : Plane} (hd : ‖D‖ ≤ 1) (ht : T ∈ Ioc (0:ℝ) 2)
    (hY : ‖Y‖ ≤ 22*T*ε) (hW : ‖W‖ ≤ 22*T*ε) :
    (1-g (z-Y))*‖D-W‖^2 - (1+g (z+Y))*‖D+W‖^2 +
      4*inner ℝ D W + 2*g z*‖D‖^2 ≤ 7744*T*δ*ε^2 := by
  obtain ⟨h₁,h₂,h₃⟩ := symmetric_values hδ hg hl hf hD z Y hY
  apply (mirror_residual hδ hd hW h₁ h₂ h₃).trans
  have hT := ht.1
  linarith [mul_le_mul_of_nonneg_right ht.2 (by positivity : 0 ≤ T*δ*ε^2)]

#print axioms symmetric_values
#print axioms mirror_residual
#print axioms reflected_bound
end Helmholtz.Concentration.Virial
end
