import HourDCoarse

/-!
Pointwise lifting on the physical two-disk. Use the closed test ball
of radius h^(n+4). The L² cost is h^(-n-4) and the modulus of
continuity costs h^(-4), so the raw L² estimate at order 2n+4
suffices. The test is applied to the sharp-disk representative.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ComplexConjugate ContDiff
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Helmholtz.P1S4Mean (test norm_test unitArea unit_pos area value)
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball)
open Helmholtz.Concentration.Shortening.Rounding.Coarse (Bounds)
open Helmholtz.Nontrapping.ShellGain.Elliptic (PoissonGradient)
open Helmholtz.Direct.Cut (synthesisValue)
open Helmholtz.HourD (coarse_increment)

variable {A C P M r k h L J : ℝ} {x y : Plane} {f : Signal} {u : Plane → ℂ}
  {m : Plane → ℝ}

theorem local_test (hr : 0 < r) (hr' : r ≤ 1/2) (hx : ‖x‖ ≤ 2)
    (he : ∀ᵐ z : Plane, z ∈ ball 3 → f z = u z)
    (hl : ∀ y, ‖y-x‖ ≤ r → ‖u y - u x‖ ≤ L) :
    (‖u x‖ - L) * (r*Real.sqrt unitArea) ≤ ‖f‖ := by
  let c := ‖u x‖-L
  have hp := unit_pos
  rcases le_or_gt c 0 with h|h
  · exact (mul_nonpos_of_nonpos_of_nonneg h (by positivity)).trans (norm_nonneg _)
  have hb : ‖(c:ℂ) • test x r‖ ≤ 1 * ‖f‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_smul (c:ℂ) (test x r),value x r,he] with y hy htest hf
    rw [hy,Pi.smul_apply,htest,one_mul]
    by_cases hz : y ∈ Metric.closedBall x r
    · rw [Metric.mem_closedBall,dist_eq_norm] at hz
      have hy' : y ∈ ball 3 := mem_ball.mpr (by linarith [norm_sub_norm_le y x])
      rw [indicator_of_mem (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm])),
        smul_eq_mul,mul_one,Complex.norm_of_nonneg h.le,hf hy']
      unfold c
      linarith [hl y hz,norm_sub_norm_le (u x) (u y),norm_sub_rev (u x) (u y)]
    · simp [hz]
  rw [norm_smul,Complex.norm_of_nonneg h.le,norm_test x hr,Helmholtz.P1S4Mean.area,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hr.le,one_mul] at hb
  exact hb

theorem lift_local (n : ℕ) (hh : 0 < h) (hu : h ≤ 1/2) (hx : ‖x‖ ≤ 2)
    (hc : 0 ≤ C) (hj : 0 ≤ J) (ha : 0 ≤ A)
    (he : ∀ᵐ z : Plane, z ∈ ball 3 → f z = u z)
    (hl : ∀ y, ‖y-x‖ ≤ 1/2 → ‖u y-u x‖ ≤ C/h^4*‖y-x‖*J)
    (hf : ‖f‖ ≤ A*h^(2*n+4)*J) :
    ‖u x‖ ≤ (C + A / Real.sqrt unitArea)*h^n*J := by
  let r := h^(n+4)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1/2 :=
    by
      unfold r
      rw [show n+4 = (n+3)+1 by omega,pow_succ]
      exact (mul_le_of_le_one_left hh.le (pow_le_one₀ hh.le (by linarith))).trans hu
  have hb (y : Plane) (hy : ‖y-x‖ ≤ r) : ‖u y-u x‖ ≤ C*h^n*J := by
    refine (hl y (hy.trans hr')).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ C/h^4)) hj).trans_eq ?_)
    unfold r
    rw [pow_add]
    field_simp
  have h₁ := (local_test hr hr' hx he hb).trans hf
  have hs : 0 < Real.sqrt unitArea := Real.sqrt_pos.mpr unit_pos
  have h₂ : ‖u x‖ - C*h^n*J ≤ A/Real.sqrt unitArea*h^n*J := by
    apply le_of_mul_le_mul_right _ (mul_pos hr hs)
    refine h₁.trans_eq ?_
    unfold r
    rw [pow_add,pow_add,mul_comm 2 n,pow_mul]
    field_simp
    <;> ring
  linarith

theorem root_increment (hm : Bounds m M) (hd : ContDiff ℝ 1 m) (x y : Plane) :
    |Real.sqrt (m y)-Real.sqrt (m x)| ≤ M * Real.sqrt M*‖y-x‖ := by
  have hp := hm.pos y
  have hq := hm.pos x
  have hM := hm.cp
  have ht : |m y - m x| ≤ M*‖y-x‖ := by
    rw [← Real.norm_eq_abs]
    exact (convex_univ : Convex ℝ (univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hd.differentiable one_ne_zero z) (fun z _ => hm.grad z) (mem_univ x) (mem_univ y)
  have hw : (Real.sqrt (m x))⁻¹ ≤ Real.sqrt M := by
    rw [← Real.sqrt_inv]
    exact Real.sqrt_le_sqrt (by simpa only [one_div] using hm.inv x)
  have h₁ : |Real.sqrt (m y)-Real.sqrt (m x)| * Real.sqrt (m x) ≤ M*‖y-x‖ := by
    refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (Real.sqrt_nonneg (m y))) (abs_nonneg _)).trans ?_
    rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
      ← abs_mul,show (Real.sqrt (m y) - Real.sqrt (m x)) *
        (Real.sqrt (m y) + Real.sqrt (m x)) = m y-m x by
        rw [mul_comm,← sq_sub_sq,Real.sq_sqrt hp.le,Real.sq_sqrt hq.le]]
    exact ht
  exact ((le_div_iff₀ (Real.sqrt_pos.mpr hq)).mpr h₁).trans
    (by
      rw [div_eq_mul_inv,mul_right_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hM.le) (norm_nonneg _))

def roughCost (P M A : ℝ) := Real.sqrt M * P * (1+M)*A + M*Real.sqrt M*A

theorem root_field (grad : PoissonGradient P) (hp : 0 ≤ P)
    (hm : Bounds m M) (hd : ContDiff ℝ 1 m) (ha : 0 ≤ A)
    (hk : 1 ≤ k) (hu : Continuous u)
    (he : Concentration.LocalResolvent.equation (1/k) m u 0)
    (hb : ∀ z, ‖u z‖ ≤ A*k^2) (hy : ‖y-x‖ ≤ 1/2) :
    ‖(Real.sqrt (m y):ℂ)*u y - (Real.sqrt (m x):ℂ)*u x‖ ≤
      roughCost P M A*k^4*‖y-x‖ := by
  have hM := hm.cp
  have hf := coarse_increment grad hp hm hd ha hk hu he hb hy
  have hk' : k^2 ≤ k^4 := by nlinarith [show 1 ≤ k^2 by nlinarith,sq_nonneg (k^2-1)]
  rw [show (Real.sqrt (m y):ℂ)*u y - (Real.sqrt (m x):ℂ)*u x =
    (Real.sqrt (m y):ℂ)*(u y-u x) + ((Real.sqrt (m y)-Real.sqrt (m x):ℝ):ℂ)*u x by
      push_cast; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_of_nonneg (Real.sqrt_nonneg _),Complex.norm_real,
    Real.norm_eq_abs]
  exact (add_le_add (mul_le_mul (Real.sqrt_le_sqrt (hm.upper _)) hf
    (norm_nonneg _) (Real.sqrt_nonneg _)) (mul_le_mul (root_increment hm hd x y)
      ((hb x).trans (mul_le_mul_of_nonneg_left hk' ha)) (norm_nonneg _) (by positivity))).trans_eq
      (by unfold roughCost;ring)

#print axioms local_test
#print axioms lift_local
#print axioms root_increment
#print axioms root_field
end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
end
