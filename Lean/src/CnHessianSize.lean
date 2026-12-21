import CnGraph

/-!
Appendix A. The same four Hessian components control the Lipschitz coefficient in the flow comparison and the Laplacian in the Gaussian curvature.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff ComplexConjugate
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Trace

def row (w : Fn) (j : Fin 2) (p : Plane) :=
  |route (basis 0) (route (basis j) w) p| + |route (basis 1) (route (basis j) w) p|
def size (w : Fn) (p : Plane) := row w 0 p + row w 1 p
def lap (w : Fn) (p : Plane) :=
  route (basis 0) (route (basis 0) w) p + route (basis 1) (route (basis 1) w) p
def impulse (w : Fn) (p : Plane) :=
  pair (2*route (basis 0) w p) (2*route (basis 1) w p)

variable {w ρ : Fn} {M : ℝ}

theorem size_nn (w : Fn) (p : Plane) : 0 ≤ size w p := by
  unfold size row
  positivity

theorem size_cont (h : test w) : Continuous (size w) := by
  have hc (j : Fin 2) : Continuous (row w j) :=
    (test_route (test_route h (basis j)) (basis 0)).1.continuous.abs.add
      (test_route (test_route h (basis j)) (basis 1)).1.continuous.abs
  exact (hc 0).add (hc 1)

theorem lap_bound (w : Fn) (p : Plane) : |lap w p| ≤ size w p := by
  unfold lap size row
  exact (abs_add_le _ _).trans (add_le_add
    (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))

theorem pair_eval (x y : ℝ) :
    pair x y 0 = x ∧ pair x y 1 = y := by simp [pair,basis]

theorem pair_coarse (v : Plane) : ‖v‖ ≤ |v 0|+|v 1| := by
  calc
    _ = ‖pair (v 0) (v 1)‖ := by rw [pair_coordinates]
    _ ≤ ‖v 0 • basis 0‖ + ‖v 1 • basis 1‖ := norm_add_le _ _
    _ = _ := by rw [norm_smul,norm_smul,basis_norm,basis_norm,
                  Real.norm_eq_abs,Real.norm_eq_abs,mul_one,mul_one]

theorem coordinate_coarse (v : Plane) (i : Fin 2) : |v i| ≤ ‖v‖ := by
  rw [← proj_eval]
  exact (abs_real_inner_le_norm (basis i) v).trans_eq (by rw [basis_norm,one_mul])

theorem scalar_coarse (A : Plane →L[ℝ] ℝ) (v : Plane) :
    |A v| ≤ (|A (basis 0)|+|A (basis 1)|)*‖v‖ := by
  have he : A v = v 0*A (basis 0)+v 1*A (basis 1) := by
    calc
      _ = A (pair (v 0) (v 1)) := by rw [pair_coordinates]
      _ = _ := by simp only [pair,map_add,map_smul,smul_eq_mul]
  rw [he,add_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,mul_comm _ ‖v‖,mul_comm _ ‖v‖]
  exact add_le_add (mul_le_mul_of_nonneg_right (coordinate_coarse v 0) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (coordinate_coarse v 1) (abs_nonneg _))

theorem impulse_axis (w : Fn) (p : Plane) (i : Fin 2) :
    impulse w p i = 2*route (basis i) w p := by
  fin_cases i <;> simp [impulse,pair,basis]

theorem impulse_diff (h : test w) : Differentiable ℝ (impulse w) := by
  have hd (j : Fin 2) := (test_route h (basis j)).1.differentiable (by norm_num)
  unfold impulse pair
  exact ((hd 0).const_mul 2 |>.smul_const (basis 0)).add
    ((hd 1).const_mul 2 |>.smul_const (basis 1))

theorem derivative_component (h : test w) (x v : Plane) (j : Fin 2) :
    (fderiv ℝ (impulse w) x v) j = 2*fderiv ℝ (route (basis j) w) x v := by
  have hd := ((test_route h (basis j)).1.differentiable (by norm_num) x).hasFDerivAt
  have h₁ := (proj j).hasFDerivAt.comp x (impulse_diff h x).hasFDerivAt
  have h₂ := hd.const_smul (2:ℝ)
  have he : (proj j) ∘ impulse w = fun p ↦ (2:ℝ) • route (basis j) w p := by
    funext p
    rw [Function.comp_apply,proj_eval,impulse_axis,smul_eq_mul]
  rw [he] at h₁
  have hh := congrArg (fun A : Plane →L[ℝ] ℝ ↦ A v) (h₁.unique h₂)
  simpa only [ContinuousLinearMap.comp_apply,proj_eval,ContinuousLinearMap.smul_apply,
    smul_eq_mul] using hh

theorem impulse_bound (h : test w) (x : Plane) :
    ‖fderiv ℝ (impulse w) x‖ ≤ 2*size w x := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) (size_nn _ _))
  intro v
  have he (j : Fin 2) : |fderiv ℝ (impulse w) x v j| ≤ 2*(row w j x*‖v‖) := by
    rw [derivative_component h,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left (scalar_coarse _ _) (by norm_num)
  exact (pair_coarse _).trans ((add_le_add (he 0) (he 1)).trans_eq (by unfold size; ring))

theorem size_supported (hi : Inversion) (hP : Plancherel) (hS : PartialSchwartz)
    (hd : Differentiation) (hc : Convolution) (hw : Continuous w)
    (hs : HasCompactSupport w) (hr : Bump ρ) (h₅ : Hfive w M) :
    ∃ A : ℝ, 0 < A ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 →
      Supported (size (smooth ρ w ε)) (A*(-Real.log ε)) := by
  obtain ⟨A,hA,hu⟩ := trace_uniform hi hP hS hd hc hw hs hr h₅
  refine ⟨16*A,by positivity,?_⟩
  intro ε hε he
  have hd' (i j : Fin 2) := (hu ε hε he (basis i) (basis j) (basis_norm i).le
    (basis_norm j).le).absolute
  have hrow (j : Fin 2) := (hd' 0 j).add (hd' 1 j)
  exact ((hrow 0).add (hrow 1)).mono (fun p ↦ le_rfl) (by ring_nf <;> exact le_rfl)

#print axioms size_nn
#print axioms size_cont
#print axioms lap_bound
#print axioms pair_eval
#print axioms pair_coarse
#print axioms coordinate_coarse
#print axioms scalar_coarse
#print axioms impulse_axis
#print axioms impulse_diff
#print axioms derivative_component
#print axioms impulse_bound
#print axioms size_supported

end Helmholtz.Concentration.Shortening.Rounding.Trace
end
