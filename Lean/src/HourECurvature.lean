import HourEExterior
import WFB1NormalizedVelocity
import WaLine
import JacobiSegmentEstimate

/-! Gaussian curvature for the conformal index n. The Hessian is
computed on Cartesian directions by differentiating log n twice. -/
noncomputable section
namespace Helmholtz.P1S5Flow.Perturb
open Set MeasureTheory Filter Helmholtz.Data Metric
open Helmholtz.Simple.OpticalVariation
open Helmholtz.Concentration.P1S5Geometry (closeTwo)
open Helmholtz.WaveWindow.Control (along traverse traverse_zero)
open Helmholtz.WFB1.Rays (gauss)
open Helmholtz.Paper.WKB (laplace_two)
open Helmholtz.Concentration (basisVec)
open scoped Real ContDiff
set_option maxHeartbeats 1900000

variable {n : Medium} {M : ℝ}

theorem secondE_along {f : Plane → ℝ} (hf : ContDiff ℝ 2 f) (x y : Plane) :
    HasDerivAt (fun t => fderiv ℝ f (traverse x y t) y)
      (fderiv ℝ (fderiv ℝ f) x y y) 0 := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  simpa using (along (hd.differentiable one_ne_zero) x y).clm_apply (hasDerivAt_const (0:ℝ) y)

theorem logE_first (hn : ContDiff ℝ 2 n.n) (x y : Plane) :
    fderiv ℝ (fun z => Real.log (n.n z)) x y = fderiv ℝ n.n x y / n.n x := by
  have hf := hn.log (fun z => (n.pos z).ne')
  have hd := (along (hn.differentiable (by norm_num)) x y).log (n.pos _).ne'
  rw [traverse_zero] at hd
  exact (along (hf.differentiable (by norm_num)) x y).unique hd

theorem logE_second (hn : ContDiff ℝ 2 n.n) (x y : Plane) :
    fderiv ℝ (fderiv ℝ (fun z => Real.log (n.n z))) x y y =
      (fderiv ℝ (fderiv ℝ n.n) x y y * n.n x - (fderiv ℝ n.n x y)^2) / (n.n x)^2 := by
  have hf := hn.log (fun z => (n.pos z).ne')
  have h := secondE_along hf x y
  simp_rw [logE_first hn] at h
  have hd := (secondE_along hn x y).div (along (hn.differentiable (by norm_num)) x y)
    (n.pos _).ne'
  rw [traverse_zero] at hd
  simpa only [pow_two] using h.unique hd

theorem logE_second_bound (hn : closeTwo n.n M) (hm : M ≤ 1/2)
    (x y : Plane) (hy : ‖y‖ = 1) :
    |fderiv ℝ (fderiv ℝ (fun z => Real.log (n.n z))) x y y| ≤ 10*M := by
  have hM := hn.sign
  have hh := hn.range hm x
  have ha : |fderiv ℝ n.n x y| ≤ M := by simpa only [hy,mul_one] using hn.apply x y
  have hb : |fderiv ℝ (fderiv ℝ n.n) x y y| ≤ M := by
    let T := fderiv ℝ (fderiv ℝ n.n) x
    rw [← Real.norm_eq_abs]
    refine ((T y).le_opNorm y).trans ?_
    rw [hy,mul_one]
    exact (T.le_opNorm y).trans (by rw [hy,mul_one]; exact (hn.2 x).2.2)
  rw [logE_second hn.1,abs_div,abs_of_nonneg (sq_nonneg (n.n x)),div_le_iff₀
    (sq_pos_of_pos (n.pos x))]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (n.pos x),abs_of_nonneg (sq_nonneg (fderiv ℝ n.n x y))]
  have hd : (1:ℝ)/4 ≤ (n.n x)^2 := by nlinarith [hh.1]
  have h₁ := mul_le_mul hb hh.2 (n.pos x).le hM
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at h₂
  nlinarith only [h₁,h₂,mul_le_mul_of_nonneg_left hm hM,
    mul_le_mul_of_nonneg_left hd hM]

theorem gaussE_bound (hn : closeTwo n.n M) (hm : M ≤ 1/2) (x : Plane) :
    |gauss n x| ≤ 20*M := by
  have hv (i : Fin 2) : ‖basisVec i‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    fin_cases i <;> simp [basisVec]
  have h := (hn.range hm x).1
  rw [gauss,abs_div,abs_neg,abs_of_pos (by linarith : 0 < 2*n.n x),laplace_two]
  refine (div_le_self (abs_nonneg _) (by linarith : 1 ≤ 2*n.n x)).trans ?_
  exact (abs_add_le _ _).trans ((add_le_add (logE_second_bound hn hm x _ (hv 0))
    (logE_second_bound hn hm x _ (hv 1))).trans_eq (by ring))

end Helmholtz.P1S5Flow.Perturb
end
