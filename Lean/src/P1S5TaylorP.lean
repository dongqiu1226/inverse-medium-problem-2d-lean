import P1S5Actual

/-!
Class C. Lemma 5.9, source/main.tex 3011–3018, 3102–3112.
Intercept derivatives of the true generator and a uniform pointwise
spatial Taylor estimate, including the two vertical directions.
-/
noncomputable section
namespace Helmholtz.P1S5Cone
open Helmholtz.Concentration Helmholtz.Concentration.MetricPair
open Helmholtz.P1S5Flow Real Set Metric
set_option maxHeartbeats 1300000

variable {D n : ℕ} {G : Plane → ℂ} {c h B : ℝ} {y z : Plane}

theorem p_deriv (hg : ContDiff ℝ D G) (hn : n < D) (κ h m θ p : ℝ) :
    HasDerivAt (iteratedDeriv n (generator G κ h m θ))
      (iteratedDeriv (n+1) (generator G κ h m θ) p) p := by
  rw [iteratedDeriv_succ]
  apply DifferentiableAt.hasDerivAt
  rw [funext (p_jet hg hn.le κ h m θ)]
  exact (((along_test hg hn (p_path h θ p) (upVec n)).const_smul
    (h⁻¹^n*secant θ^(n+1))).const_mul (Complex.I * ((κ*h^m:ℝ) : ℂ))).differentiableAt

theorem intercept_bound (z : Plane) (θ : ℝ) : |intercept z θ| ≤ 2*‖z‖ := by
  unfold intercept
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,two_mul ‖z‖]
  apply add_le_add
  · exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans
      ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le z 1))
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans
    ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le z 0))

theorem intercept_segment (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1) (θ : ℝ)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ w : Plane, ‖w‖ ≤ 1 ∧ intercept w θ = intercept z θ + t*intercept (y-z) θ := by
  let w := (1-t) • z + t • y
  refine ⟨w,?_,?_⟩
  · have h := norm_add_le ((1-t) • z) (t • y)
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
      Real.norm_of_nonneg ht.1] at h
    exact h.trans (by nlinarith [ht.1,ht.2])
  simp only [w,intercept,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
  ring

theorem scalar_taylor {f g u : ℝ → ℂ} {d : ℝ} (hB : 0 ≤ B)
    (hf : ∀ t, HasDerivAt f ((d:ℂ)*g t) t)
    (hg : ∀ t, HasDerivAt g ((d:ℂ)*u t) t)
    (hu : ∀ t ∈ Icc (0:ℝ) 1, ‖u t‖ ≤ B) :
    ‖f 1 - f 0 - (d:ℂ)*g 0‖ ≤ B*d^2 := by
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h₁ : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have h (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖g t-g 0‖ ≤ |d| * B := by
    have hb (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : ‖deriv g x‖ ≤ |d| * B := by
      rw [(hg x).deriv,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hu x hx) (abs_nonneg _)
    refine ((convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => (hg x).differentiableAt) hb h₀ ht).trans ?_
    rw [sub_zero,Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_right (by positivity) ht.2
  let r := fun t : ℝ => f t - (t:ℂ)*((d:ℂ)*g 0)
  have hr (t : ℝ) : HasDerivAt r ((d:ℂ)*(g t-g 0)) t :=
    ((hf t).sub ((Complex.ofRealCLM.hasDerivAt).mul_const ((d:ℂ)*g 0))).congr_deriv
      (by simp [mul_sub])
  have hb (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : ‖deriv r x‖ ≤ B*d^2 := by
    rw [(hr x).deriv,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (h x hx) (abs_nonneg _)).trans_eq ?_
    rw [← mul_assoc,← pow_two,sq_abs,mul_comm]
  have hs := (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (hr x).differentiableAt) hb h₀ h₁
  simpa [r,sub_right_comm] using hs

#print axioms p_deriv
#print axioms intercept_bound
#print axioms intercept_segment
#print axioms scalar_taylor
end Helmholtz.P1S5Cone
end
