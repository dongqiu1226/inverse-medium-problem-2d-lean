import Helmholtz.P1S4Mode

/-! Lemma 4.2, C. Uniform pointwise bounds for the two Fourier
row amplitudes of a momentum-localized cutoff. -/
noncomputable section
open Set Metric Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Mode
open scoped Real ContDiff
namespace Helmholtz.P1S4Rows

def value (b : Pair → ℂ) (h : ℝ) (x ξ : Plane) := mode x ξ * b (x,(2*π*h) • ξ)

theorem mode_lip (x y ξ : Plane) :
    ‖mode x ξ - mode y ξ‖ ≤ (2*π)*dist x y * ‖ξ‖ := by
  have he : mode x ξ - mode y ξ = (mode (x-y) ξ - 1) * mode y ξ := by
    rw [sub_mul,one_mul,mode_eq,mode_eq,mode_eq,← Complex.exp_add,inner_sub_left]
    push_cast
    ring_nf
  have hs : ‖mode (x-y) ξ - 1‖ ≤ ‖2*π*inner ℝ (x-y) ξ‖ := by
    rw [mode_eq,mul_comm _ Complex.I]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  rw [he,norm_mul,mode_norm,mul_one]
  refine hs.trans ?_
  rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*π),dist_eq_norm,mul_assoc (2*π) ‖x-y‖ ‖ξ‖]
  exact mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜:=ℝ) (x-y) ξ) (by positivity)

variable {b : Pair → ℂ} {h C R : ℝ}

structure Budget (b : Pair → ℂ) (C R : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ b
  radius : 0 < R
  pos : 0 < C
  symbol : ∀ p, ‖b p‖ ≤ C
  derivative : ∀ p, ‖fderiv ℝ b p‖ ≤ C
  support : ∀ p, b p ≠ 0 → ‖p.2‖ ≤ 2*π*R

theorem Budget.vanish (hb : Budget b C R) (hh : 0 < h)
    (x ξ : Plane) (hx : ξ ∉ closedBall 0 (R/h)) : value b h x ξ = 0 := by
  have hz : b (x,(2*π*h) • ξ) = 0 := by
    by_contra hn
    have he := hb.support _ hn
    change ‖(2*π*h) • ξ‖ ≤ 2*π*R at he
    rw [norm_smul,Real.norm_of_nonneg (by positivity),mul_assoc] at he
    apply hx
    rw [mem_closedBall,dist_zero_right,le_div_iff₀ hh,mul_comm]
    exact le_of_mul_le_mul_left he (by positivity)
  rw [value,hz,mul_zero]

theorem Budget.bound (hb : Budget b C R) (h : ℝ) (x ξ : Plane) : ‖value b h x ξ‖ ≤ C := by
  rw [value,norm_mul,mode_norm,one_mul]
  exact hb.symbol _

theorem Budget.lip (hb : Budget b C R) (hh : 0 < h) (hone : h ≤ 1)
    (x y ξ : Plane) (hξ : ξ ∈ closedBall 0 (R/h)) :
    ‖value b h x ξ - value b h y ξ‖ ≤ ((2*π*R+1)*C/h) * dist x y := by
  let v := (2*π*h) • ξ
  have hv : ‖b (x,v)-b (y,v)‖ ≤ C * dist x y := by
    have h₁ := (convex_univ : Convex ℝ (univ : Set Pair)).norm_image_sub_le_of_norm_fderiv_le
      (fun p _ => hb.smooth.differentiable (by simp) p) (fun p _ => hb.derivative p)
      (mem_univ (y,v)) (mem_univ (x,v))
    rw [← dist_eq_norm (x,v) (y,v),Prod.dist_eq,dist_self,max_eq_left dist_nonneg] at h₁
    exact h₁
  have he : value b h x ξ - value b h y ξ =
      (mode x ξ - mode y ξ)*b (x,v) + mode y ξ*(b (x,v)-b (y,v)) := by
    unfold value v
    ring
  have hp := hb.pos
  have hq := hb.radius
  rw [mem_closedBall,dist_zero_right] at hξ
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,mode_norm,one_mul]
  have ht := (mode_lip x y ξ).trans (mul_le_mul_of_nonneg_left hξ (by positivity))
  refine (add_le_add (mul_le_mul ht (hb.symbol (x,v)) (norm_nonneg _)
    (by positivity)) hv).trans ?_
  refine (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
    (le_div_iff₀ hh |>.mpr (mul_le_of_le_one_right hp.le hone)) dist_nonneg)).trans_eq ?_
  ring

#print axioms mode_lip
#print axioms Budget.vanish
#print axioms Budget.bound
#print axioms Budget.lip
end Helmholtz.P1S4Rows
end
